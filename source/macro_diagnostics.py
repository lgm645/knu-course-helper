"""Low-overhead, privacy-filtered diagnostics. No browser or network access."""
import datetime
import itertools
import json
import logging
from logging.handlers import RotatingFileHandler
import os
import queue
import re
import threading
from time import perf_counter_ns

_TRACE_IDS = itertools.count(1)
_MARKS = frozenset({
    "lookup_started", "http_response", "json_started", "json_finished",
    "lookup_finished", "vacancy_detected", "attempt_started",
    "lock_wait_started", "lock_acquired",
    "keepalive_pause_started", "keepalive_pause_finished",
    "modal_wait_started", "modal_wait_finished",
    "click_started", "click_finished",
    "confirmation_seen", "confirmation_accepted", "result_seen",
    "result_dismissed", "attempt_finished",
})
_SPANS = {
    "lookup_total_ms": ("lookup_started", "lookup_finished"),
    "json_parse_ms": ("json_started", "json_finished"),
    "vacancy_to_lock_ms": ("vacancy_detected", "lock_acquired"),
    "driver_lock_wait_ms": ("lock_wait_started", "lock_acquired"),
    "keepalive_pause_ms": ("keepalive_pause_started", "keepalive_pause_finished"),
    "modal_wait_ms": ("modal_wait_started", "modal_wait_finished"),
    "preflight_to_click_ms": ("lock_acquired", "click_started"),
    "click_command_ms": ("click_started", "click_finished"),
    "vacancy_to_click_ms": ("vacancy_detected", "click_started"),
    "click_to_confirmation_ms": ("click_started", "confirmation_accepted"),
    "confirmation_to_result_ms": ("confirmation_accepted", "result_seen"),
    "vacancy_to_result_ms": ("vacancy_detected", "result_seen"),
    "attempt_total_ms": ("attempt_started", "attempt_finished"),
}
_OUTCOMES = frozenset({
    "success", "failed", "busy", "blocked", "no_button", "unknown", "stale",
    "auth_expired", "session_unavailable", "found", "not_found", "error",
})


def redact(text, secrets=()):
    text = str(text)
    for value in sorted(set(str(s) for s in secrets if s), key=len, reverse=True):
        text = text.replace(value, "[비공개]")
    text = re.sub(r"https?://[^\s]+", "[URL 비공개]", text, flags=re.I)
    text = re.sub(r"\b\d{5,}:[A-Za-z0-9_-]{15,}\b", "[토큰 비공개]", text)
    text = re.sub(
        r"(?im)\b(cookie|authorization|jsessionid|password|passwd|pssrd|"
        r"studentno|stdno|user_?id|bot_token|chat_id|kornNm)\b[\"']?\s*[:=]\s*[^\r\n]+",
        r"\1=[비공개]", text,
    )
    text = re.sub(r"\b\d{10}\b", "[식별자 비공개]", text)
    return text[:8192]


class TimingTrace:
    """Capture monotonic worker timestamps; format only after critical work."""
    def __init__(self, kind, course="", parent=None, clock=None, wall=None):
        self.clock = clock or perf_counter_ns
        self.start_ns = self.clock()
        self.start_wall = wall or datetime.datetime.now().astimezone()
        self.kind = kind
        self.course = str(course)[:80]
        self.trace_id = f"{os.getpid()}-{next(_TRACE_IDS)}"
        self.parent_id = parent.trace_id if parent else None
        self.marks = {}
        self.http_attempts = []
        if parent and "vacancy_detected" in parent.marks:
            self.marks["vacancy_detected"] = parent.marks["vacancy_detected"]

    def mark(self, name):
        if name in _MARKS:
            self.marks.setdefault(name, self.clock())

    def request_started(self, attempt):
        item = {"attempt": int(attempt), "start_ns": self.clock()}
        self.http_attempts.append(item)
        return item

    def request_finished(self, item, http_status=None, error=False):
        item["end_ns"] = self.clock()
        item["http_status"] = int(http_status) if http_status is not None else None
        item["error"] = bool(error)
        if not error:
            self.marks["http_response"] = item["end_ns"]

    def _wall_at(self, ns):
        value = self.start_wall + datetime.timedelta(microseconds=(ns - self.start_ns) / 1000)
        return value.isoformat(timespec="milliseconds")

    def record(self, outcome):
        spans = {}
        for key, (start, end) in _SPANS.items():
            a, b = self.marks.get(start), self.marks.get(end)
            spans[key] = round((b - a) / 1_000_000, 3) if a is not None and b is not None else None
        requests = []
        for item in self.http_attempts:
            end = item.get("end_ns")
            requests.append({
                "attempt": item["attempt"],
                "started_at": self._wall_at(item["start_ns"]),
                "elapsed_ms": round((end - item["start_ns"]) / 1_000_000, 3) if end is not None else None,
                "http_status": item.get("http_status"),
                "error": item.get("error", False),
            })
        return {
            "event": "timing", "kind": self.kind, "trace_id": self.trace_id,
            "parent_id": self.parent_id, "course": self.course,
            "outcome": outcome if outcome in _OUTCOMES else "unknown",
            "started_at": self.start_wall.isoformat(timespec="milliseconds"),
            "events": {name: self._wall_at(ns) for name, ns in self.marks.items()},
            "durations_ms": spans, "http_attempts": requests,
        }

    @staticmethod
    def summary(record):
        def value(key):
            number = record["durations_ms"].get(key)
            return "미수행" if number is None else f"{number:.3f}ms"
        if record["kind"] == "lookup":
            attempts = record["http_attempts"]
            http = "/".join("미완료" if r["elapsed_ms"] is None else f'{r["elapsed_ms"]:.3f}ms'
                            for r in attempts) or "미수행"
            return (f'[성능 조회 {record["trace_id"]}] 결과={record["outcome"]}, '
                    f'HTTP각시도={http}, JSON={value("json_parse_ms")}, '
                    f'조회전체={value("lookup_total_ms")}')
        return (f'[성능 신청 {record["trace_id"]}] 결과={record["outcome"]}, '
                f'잠금대기={value("driver_lock_wait_ms")}, '
                f'세션중지={value("keepalive_pause_ms")}, '
                f'로딩확인={value("modal_wait_ms")}, '
                f'클릭전검사={value("preflight_to_click_ms")}, '
                f'클릭예약명령={value("click_command_ms")}, '
                f'여석→클릭예약={value("vacancy_to_click_ms")}, '
                f'클릭예약→확인승인={value("click_to_confirmation_ms")}, '
                f'확인승인→결과관측={value("confirmation_to_result_ms")}, '
                f'시도전체={value("attempt_total_ms")}')


class DiagnosticLog:
    """Bounded nonblocking queue; disk I/O and rotation happen only in one worker."""
    def __init__(self, directory, queue_size=4096, max_bytes=5 * 1024 * 1024, backups=3):
        run_id = datetime.datetime.now().strftime("%Y%m%d_%H%M%S_%f") + f"_{os.getpid()}"
        self.text_path = os.path.join(directory, f"knu_{run_id}.log")
        self.timing_path = os.path.join(directory, f"knu_{run_id}.timing.jsonl")
        self.directory = directory
        self.max_bytes = max_bytes
        self.backups = backups
        self._queue = queue.Queue(maxsize=queue_size)
        self._lock = threading.Lock()
        self._secrets = ()
        self._accepting = True
        self._dropped = 0
        self._stop = threading.Event()
        self.ready = threading.Event()
        self.error = None
        self._thread = threading.Thread(target=self._write_loop, daemon=True, name="diagnostic-log")
        self._thread.start()

    def register_secrets(self, *values):
        with self._lock:
            self._secrets = tuple(set(self._secrets).union(str(v) for v in values if v))

    def sanitize(self, text):
        with self._lock:
            secrets = self._secrets
        return redact(text, secrets)

    def _enqueue(self, item):
        with self._lock:
            if not self._accepting or self.error:
                return False
            try:
                self._queue.put_nowait(item)
                return True
            except queue.Full:
                self._dropped += 1
                return False

    def message(self, text, timestamp=None):
        stamp = timestamp or datetime.datetime.now().astimezone().isoformat(timespec="milliseconds")
        line = f"[{stamp}] {self.sanitize(text)}"
        self._enqueue(("message", line, None))
        return line

    def timing(self, record):
        # TimingTrace uses allowlisted fields; no exception or server response text.
        safe = dict(record)
        safe["course"] = self.sanitize(safe.get("course", ""))
        summary = self.sanitize(TimingTrace.summary(safe))
        line = f'[{safe["started_at"]}] {summary}'
        self._enqueue(("timing", line, json.dumps(safe, ensure_ascii=False)))
        return line

    @staticmethod
    def _emit(handler, text):
        handler.emit(logging.LogRecord("knu", logging.INFO, "", 0, text, (), None))

    def _write_loop(self):
        handlers = []
        try:
            os.makedirs(self.directory, exist_ok=True)
            for path in (self.text_path, self.timing_path):
                handler = RotatingFileHandler(path, maxBytes=self.max_bytes,
                                              backupCount=self.backups, encoding="utf-8")
                # Logging normally swallows write errors; report a safe category instead.
                def failed(record):
                    self.error = "파일 쓰기 실패"
                handler.handleError = failed
                handler.setFormatter(logging.Formatter("%(message)s"))
                handlers.append(handler)
            self.ready.set()
            while not self._stop.is_set() or not self._queue.empty():
                try:
                    kind, line, structured = self._queue.get(timeout=0.1)
                except queue.Empty:
                    continue
                try:
                    with self._lock:
                        dropped, self._dropped = self._dropped, 0
                    if dropped:
                        self._emit(handlers[0], f"[로그 경고] 저장 대기열 초과로 {dropped}개 기록 누락")
                    self._emit(handlers[0], line)
                    if kind == "timing":
                        self._emit(handlers[1], structured)
                finally:
                    self._queue.task_done()
        except Exception:
            self.error = "로그 파일을 열거나 기록할 수 없음"
        finally:
            self.ready.set()
            for handler in handlers:
                try:
                    handler.close()
                except Exception:
                    pass

    def close(self, timeout=2):
        with self._lock:
            self._accepting = False
        self._stop.set()
        self._thread.join(timeout)
        return not self._thread.is_alive()
