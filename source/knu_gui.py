import json
from time import sleep, monotonic
import requests
import re
import threading
import tkinter as tk
from tkinter import scrolledtext, messagebox, ttk
import datetime
import os
import io
import queue
from macro_diagnostics import DiagnosticLog, TimingTrace

from selenium import webdriver
from selenium.webdriver.common.by import By
from selenium.webdriver.common.alert import Alert
from selenium.webdriver.common.keys import Keys
from selenium.webdriver.chrome.options import Options
from dotenv import load_dotenv
from PIL import Image, ImageTk

try:
    import winsound
except ImportError:  # Windows가 아니면 비프음 생략
    winsound = None

# 조회(크롤링) 간격 (초). 공개 API에 병렬 요청을 보내지는 않는다.
POLL_INTERVAL = 0.3

# KNU 서버가 간헐적으로 500(fail.common.msg)을 반환하므로 즉시 재시도로 흡수한다.
# 실측: 1차 성공률 약 75%, 0.7초 뒤 재시도하면 사실상 100% 복구.
API_RETRIES = 3
API_RETRY_DELAY = 0.7
API_TIMEOUT = 15

# 여석 감지 후 '신청' 버튼을 다시 누르기까지의 간격 (초)
CLICK_INTERVAL = 0.05
# 한 번의 시도에서 누를 엔터 횟수 / 엔터 사이 간격 (초)
ENTERS_PER_ATTEMPT = 3
ENTER_INTERVAL = 0.01
# 신청 확인 팝업은 로컬 ChromeDriver에서 짧은 간격으로 확인한다.
# 학교 서버에 추가 요청을 보내는 값이 아니므로, 낮춰도 조회 부하는 늘지 않는다.
ALERT_POLL_INTERVAL = 0.01
GUI_LOG_DRAIN_MS = 25
GUI_LOG_QUEUE_SIZE = 2000
# 팝업이 뜨기를 기다리는 최대 시간 (초).
# 서버 처리가 늦어 결과 팝업이 몇 초 뒤에 뜨는 경우가 있어 넉넉히 잡는다.
ALERT_WAIT_EACH = 8
# 마지막 엔터는 잔여 팝업만 짧게 확인한다.
ALERT_WAIT_LAST = 1
# 결과 판정 키워드. 검사 순서는 실패 -> 혼잡 -> 성공 (실패 신호를 먼저 걸러낸다).
# 예: "수강정원이 초과되었습니다"는 '되었습니다'를 포함하지만 '초과'가 먼저 걸린다.
FAIL_KEYWORDS = ("초과", "불가", "실패", "취소", "아닙니다", "없습니다")
BUSY_KEYWORDS = ("작업", "오류")
SUCCESS_KEYWORDS = ("완료", "성공", "되었습니다")
# 로그인 세션이 끝났다는 문구는 "되었습니다"를 포함할 수 있으므로 성공보다 먼저 판정한다.
AUTH_EXPIRED_KEYWORDS = (
    "사용자 인가 정보가 초기화",
    "다시 로그인",
    "로그인 해 주십시오",
    "로그인해 주십시오",
    "세션이 종료",
    "세션 만료",
)
# 이 문구가 보이면 결과가 확정된 것으로 보고 더 기다리지 않는다.
DECISIVE_KEYWORDS = AUTH_EXPIRED_KEYWORDS + FAIL_KEYWORDS + BUSY_KEYWORDS + SUCCESS_KEYWORDS
# 로딩 오버레이(__progressModal)가 사라질 때까지 기다리는 최대 시간 (초)
PROGRESS_MODAL_ID = "__progressModal"
PROGRESS_MODAL_TIMEOUT = 10
# 여석 감지 후 '신청'을 최대 몇 번까지 시도할지
MAX_APPLY_ATTEMPTS = 5
# 이 시간이 지난 뒤에는 새 시도를 시작하지 않는다. 이미 진행 중인 Selenium
# 명령과 서버 응답은 안전하게 끝까지 처리하므로 실제 반환은 더 늦을 수 있다.
APPLY_BURST_TIMEOUT = 5.0

SUGANG_URL = "https://sugang.knu.ac.kr"
PROFILE_DIR_ENV = "KNU_PROFILE_DIR"
ACCOUNT_LABEL_ENV = "KNU_ACCOUNT_LABEL"
# 텍스트가 정확히 '신청'인 링크만 잡는다. '삭제'/'신청취소'는 절대 매칭되지 않는다.
APPLY_XPATH = "//tbody[@id='grid02']//a[normalize-space(text())='신청']"
# 동기 WebElement.click()은 confirm 창이 열린 상태에서 수 초간 반환되지 않는
# ChromeDriver 사례가 있었다. 클릭을 다음 브라우저 이벤트로 예약하면 명령은
# 즉시 반환되고 Python이 곧바로 확인창을 승인할 수 있다.
SCHEDULE_APPLY_CLICK_SCRIPT = r"""
const xpath = String(arguments[0] || "");
const findButton = function () {
    return document.evaluate(
        xpath, document, null, XPathResult.FIRST_ORDERED_NODE_TYPE, null
    ).singleNodeValue;
};
const isApplyButton = function (node) {
    return Boolean(node && node.isConnected
        && (node.textContent || "").replace(/\s+/g, "") === "신청");
};
const button = findButton();
if (!isApplyButton(button)) return "";

const previous = window.__knuScheduledApplyClick;
if (previous && typeof previous.cancel === "function") previous.cancel();

const token = String(Date.now()) + "-" + Math.random().toString(36).slice(2);
let channel = null;
let timerId = null;
const state = {
    token,
    cancelled: false,
    cancel() {
        this.cancelled = true;
        if (timerId !== null) window.clearTimeout(timerId);
        if (channel) {
            channel.port1.onmessage = null;
            channel.port1.close();
            channel.port2.close();
        }
        if (window.__knuScheduledApplyClick === this) {
            window.__knuScheduledApplyClick = null;
        }
    }
};

const fire = function () {
    if (state.cancelled || window.__knuScheduledApplyClick !== state) return;
    // 예약 뒤 표가 다시 그려지거나 링크가 '삭제'로 바뀌었으면 절대 누르지 않는다.
    const current = findButton();
    if (current !== button || !isApplyButton(button)) {
        state.cancel();
        return;
    }
    window.__knuScheduledApplyClick = null;
    if (channel) {
        channel.port1.onmessage = null;
        channel.port1.close();
        channel.port2.close();
    }
    button.click();
};

window.__knuScheduledApplyClick = state;
// MessageChannel은 백그라운드 창의 timer throttling을 피하면서 현재 JS 호출 뒤에 실행된다.
if (typeof MessageChannel === "function") {
    channel = new MessageChannel();
    channel.port1.onmessage = fire;
    channel.port2.postMessage(0);
} else {
    timerId = window.setTimeout(fire, 0);
}
return token;
"""

CANCEL_APPLY_CLICK_SCRIPT = r"""
const token = String(arguments[0] || "");
const state = window.__knuScheduledApplyClick;
if (!state || state.token !== token || typeof state.cancel !== "function") return false;
state.cancel();
return true;
"""
# 신청이 완료되면 같은 자리의 버튼이 '삭제'로 바뀐다. 존재 확인용으로만 쓰고 절대 클릭하지 않는다.
REGISTERED_XPATH = "//tbody[@id='grid02']//a[normalize-space(text())='삭제']"

# 서버 세션은 약 20분 동안 요청이 없으면 만료된다. 정상 로그인 여부를 5분마다
# 실제 수강신청 서버에 확인한다. 브라우저의 현재 쿠키는 fetch가 직접 사용하며
# Python 코드/로그/설정 파일로 복사하지 않는다.
SESSION_KEEPALIVE_URL = (
    f"{SUGANG_URL}/web/stddm/lssrq/sugang/studentInfoUdc/"
    "selectStudenAttlctInfoUdc"
)
SESSION_RULE_CODE = "STLR001700001"
SESSION_KEEPALIVE_INTERVAL = 5 * 60
SESSION_KEEPALIVE_RETRY_INTERVAL = 30
SESSION_KEEPALIVE_REQUEST_TIMEOUT = 10
SESSION_KEEPALIVE_WATCHDOG_INTERVAL = 5
SESSION_INITIAL_FAILURE_LIMIT = 3
# 마지막 정상 확인 뒤 15분이 지나면 실제 20분 만료보다 앞서 자동신청을 차단한다.
SESSION_SAFE_AGE = 15 * 60
SESSION_LIFETIME = 20 * 60

# 이 스크립트는 fetch를 시작한 즉시 Selenium으로 제어권을 돌려준다. 응답 본문이나
# 개인정보는 window 상태에 저장하지 않고, 아래의 정제된 상태값만 남긴다.
SESSION_KEEPALIVE_INSTALL_SCRIPT = r"""
const endpoint = arguments[0];
const payload = arguments[1];
const timeoutMs = arguments[2];
const lifetimeMs = arguments[3];

const old = window.__knuSessionKeepalive;
if (old && typeof old.dispose === 'function') {
    old.dispose();
}
const generation = Number(old && old.generation || 0) + 1;

function pad(value) {
    return String(value).padStart(2, '0');
}

function formatLocalTimestamp(date) {
    return String(date.getFullYear())
        + pad(date.getMonth() + 1)
        + pad(date.getDate())
        + pad(date.getHours())
        + pad(date.getMinutes())
        + pad(date.getSeconds());
}

const state = {
    generation,
    seq: 0,
    status: 'starting',
    detail: 'starting',
    checkedAt: 0,
    lastOkAt: 0,
    httpStatus: 0,
    consecutiveFailures: 0,
    inFlight: false,
    paused: false,
    disposed: false,
    controller: null,

    publicState() {
        return {
            generation: this.generation,
            seq: this.seq,
            status: this.status,
            detail: this.detail,
            checkedAt: this.checkedAt,
            lastOkAt: this.lastOkAt,
            httpStatus: this.httpStatus,
            consecutiveFailures: this.consecutiveFailures,
            inFlight: this.inFlight
        };
    },

    update(status, detail, httpStatus) {
        this.seq += 1;
        this.status = status;
        this.detail = detail;
        this.checkedAt = Date.now();
        this.httpStatus = Number(httpStatus || 0);
        if (status === 'ok') {
            this.lastOkAt = this.checkedAt;
            this.consecutiveFailures = 0;
        } else {
            this.consecutiveFailures += 1;
        }
    },

    setPaused(value) {
        this.paused = Boolean(value);
        if (this.paused && this.controller) {
            this.controller.abort();
        }
    },

    dispose() {
        this.disposed = true;
        this.paused = true;
        if (this.controller) {
            this.controller.abort();
        }
    },

    async runNow() {
        if (this.disposed || this.paused || this.inFlight) {
            return false;
        }
        this.inFlight = true;
        const controller = new AbortController();
        this.controller = controller;
        const timeoutId = setTimeout(() => controller.abort(), timeoutMs);

        try {
            const response = await fetch(endpoint, {
                method: 'POST',
                credentials: 'same-origin',
                cache: 'no-store',
                headers: {
                    'Accept': 'application/json, text/javascript, */*; q=0.01',
                    'Content-Type': 'application/json',
                    'X-Requested-With': 'XMLHttpRequest',
                    'isAjax': 'true'
                },
                body: JSON.stringify(payload),
                signal: controller.signal
            });

            if (this.disposed || this.paused || window.__knuSessionKeepalive !== this) {
                return false;
            }

            const contentType = String(response.headers.get('content-type') || '').toLowerCase();
            let body = null;
            let looksLikeLoginHtml = false;
            if (contentType.includes('json')) {
                try {
                    body = await response.json();
                } catch (_) {
                    body = null;
                }
            } else {
                const sample = String(await response.text()).slice(0, 400).toLowerCase();
                // 일반 500 오류 HTML은 로그인 만료로 단정하지 않는다.
                looksLikeLoginHtml = response.status < 500
                    && (sample.includes('login') || sample.includes('로그인'));
            }

            if (this.disposed || this.paused || window.__knuSessionKeepalive !== this) {
                return false;
            }

            const finalUrl = String(response.url || '').toLowerCase();
            const message = String(
                body && (body.msg || body.message || (body.data && body.data.message)) || ''
            );
            const authKeyword = /사용자\s*인가|다시\s*로그인|로그인\s*해?\s*주십시오|세션\s*(만료|종료)/i;
            const authExpired = response.status === 401
                || response.status === 403
                || response.redirected
                || /login|gate\.knu\.ac\.kr/.test(finalUrl)
                || looksLikeLoginHtml
                || authKeyword.test(message);

            const data = body && body.data;
            const valid = response.ok
                && contentType.includes('json')
                && body && body.success === true
                && data
                && String(data.estblYear || '') === String(payload.search.estblYear)
                && String(data.estblSmstrSctcd || '') === String(payload.search.estblSmstrSctcd)
                && Boolean(data.stdno);

            // 인증 만료 신호는 응답 외형이 정상이어도 항상 최우선이다.
            if (authExpired) {
                this.update('auth_expired', 'authentication_required', response.status);
                this.paused = true;
            } else if (valid) {
                this.update('ok', 'authenticated', response.status);
                const expiresAt = new Date(Date.now() + lifetimeMs);
                sessionStorage.setItem('sessionTimeOutTime', formatLocalTimestamp(expiresAt));
                const timerDisplay = document.getElementById('lbl_sessionTimeOutDisp');
                if (timerDisplay) {
                    timerDisplay.textContent = '20:00';
                }
            } else {
                this.update('invalid_response', 'verification_failed', response.status);
            }
        } catch (error) {
            if (!this.disposed && !this.paused && window.__knuSessionKeepalive === this) {
                const detail = error && error.name === 'AbortError' ? 'timeout' : 'network_error';
                this.update('network_error', detail, 0);
            }
        } finally {
            clearTimeout(timeoutId);
            if (window.__knuSessionKeepalive === this) {
                this.inFlight = false;
                this.controller = null;
            }
        }
        return true;
    }
};

window.__knuSessionKeepalive = state;
void state.runNow();
return {generation: state.generation};
"""

SESSION_KEEPALIVE_STATE_SCRIPT = r"""
const state = window.__knuSessionKeepalive;
return state && typeof state.publicState === 'function' ? state.publicState() : null;
"""

SESSION_KEEPALIVE_RUN_SCRIPT = r"""
const state = window.__knuSessionKeepalive;
if (!state || typeof state.runNow !== 'function') return false;
if (state.status === 'auth_expired' || state.disposed) return false;
state.setPaused(false);
void state.runNow();
return true;
"""

SESSION_KEEPALIVE_PAUSE_SCRIPT = r"""
const state = window.__knuSessionKeepalive;
if (state && typeof state.setPaused === 'function') state.setPaused(arguments[0]);
return Boolean(state);
"""


def resolve_runtime_profile():
    """계정별 설정·로그 폴더와 표시 이름을 실행 초기에 한 번 확정한다."""
    script_dir = os.path.dirname(os.path.abspath(__file__))
    configured = os.getenv(PROFILE_DIR_ENV, "").strip()
    profile_dir = os.path.abspath(configured) if configured else script_dir
    explicit = bool(configured)
    label = os.getenv(ACCOUNT_LABEL_ENV, "").strip()
    if not label:
        profile_name = os.path.basename(profile_dir).lower()
        label = "2번 계정" if profile_name == "account2" else "1번 계정"
    return profile_dir, explicit, label


def find_env_file(profile_dir=None):
    """명시 프로필은 그 폴더만, 하위호환 실행은 기존 상위 경로를 찾는다."""
    if profile_dir is not None:
        candidate = os.path.join(os.path.abspath(profile_dir), ".env")
        return candidate if os.path.isfile(candidate) else None

    here = os.path.dirname(os.path.abspath(__file__))
    for _ in range(4):
        candidate = os.path.join(here, ".env")
        if os.path.exists(candidate):
            return candidate
        parent = os.path.dirname(here)
        if parent == here:
            break
        here = parent
    return None

class KNUMacroApp:
    def __init__(self, root):
        self.root = root
        (self.profile_dir,
         self.explicit_profile,
         self.account_label) = resolve_runtime_profile()
        os.makedirs(self.profile_dir, exist_ok=True)
        self.root.title(f"KNU 수강신청 매크로 - {self.account_label}")
        # 창 크기를 충분히 크게 설정하고 크기 고정
        self.root.geometry("600x840")
        self.root.minsize(600, 840)
        self.root.maxsize(600, 840)
        self.root.resizable(False, False)
        
        # 설정 파일 경로
        self.config_file = os.path.join(self.profile_dir, "knu_settings.json")
        
        # 학기 정보 설정
        self.semester_options = [
            ("1학기", "CMBS001400001"),
            ("2학기", "CMBS001400002"),
            ("계절학기(동계)", "CMBS001400003"),
            ("계절학기(하계)", "CMBS001400004")
        ]
        
        # 변수 초기화
        self.BOT_TOKEN = ""
        self.CHAT_ID = ""
        self.subj_cd = ""
        self.year = str(datetime.datetime.now().year)
        self.semester_code = "CMBS001400001"  # 기본값: 1학기
        self.std = 0
        self.running = False
        self.thread = None
        # 중지 직후 재시작해도 이전 조회 스레드가 새 실행에 끼어들지 못하게 구분한다.
        self.crawl_generation = 0

        # Selenium 관련 상태
        self.driver = None
        self.driver_lock = threading.Lock()  # 드라이버는 항상 한 스레드만 만진다
        # 상태 변경은 짧게 직렬화한다. 이 락을 가진 채 driver_lock을 기다리지 않는다.
        self.session_state_lock = threading.RLock()
        self.browser_ready = False           # 캡차까지 통과해 '신청' 대기 상태인가
        self.captcha_photo = None            # PhotoImage는 참조를 유지해야 표시된다
        self.applied = False                 # 신청 성공 여부
        self.browser_generation = 0          # 이전 브라우저/감시 스레드의 뒤늦은 결과 차단
        self.browser_context = None           # (과목코드, 연도, 학기) 고정값
        self.session_expired_notified = False
        self.session_last_ok_monotonic = 0.0
        self.apply_pending = threading.Event()  # 신청 중에는 세션 확인이 양보한다
        self.apply_committed = None             # 제출 시작 경계가 지난 현재 시도
        self.last_apply_vacancy_key = None      # 같은 여석 스냅샷의 무한 재신청 방지
        self.closing = False

        # 실행별 파일, 계정 폴더별 분리. 디스크 기록은 전용 스레드가 담당한다.
        self._gui_thread_id = threading.get_ident()
        self._gui_log_queue = queue.Queue(maxsize=GUI_LOG_QUEUE_SIZE)
        self._diagnostic_error_shown = False
        self.diagnostics = DiagnosticLog(
            os.path.join(self.profile_dir, "logs")
        )

        # UI 구성 요소 생성
        self.create_widgets()
        self.root.after(GUI_LOG_DRAIN_MS, self._drain_gui_logs)
        self.log(f"실행 프로필: {self.account_label}")
        self.log(f"실행 로그: logs/{os.path.basename(self.diagnostics.text_path)}")
        self.log(f"정밀 시간 로그: logs/{os.path.basename(self.diagnostics.timing_path)}")
        
        # 저장된 설정 불러오기
        self.load_settings()
        
        # 프로그램 종료 시 설정 저장
        self.root.protocol("WM_DELETE_WINDOW", self.on_closing)
    
    def create_widgets(self):
        # 프레임 생성
        input_frame = ttk.LabelFrame(self.root, text="입력 설정")
        input_frame.pack(fill="x", padx=10, pady=5)
        
        # 년도 및 학기 선택 프레임
        year_semester_frame = ttk.Frame(input_frame)
        year_semester_frame.grid(row=0, column=0, columnspan=2, padx=5, pady=5, sticky="w")
        
        ttk.Label(year_semester_frame, text="개설년도:").grid(row=0, column=0, padx=5, pady=5, sticky="w")
        self.year_entry = ttk.Entry(year_semester_frame, width=6)
        self.year_entry.insert(0, self.year)
        self.year_entry.grid(row=0, column=1, padx=5, pady=5, sticky="w")
        
        ttk.Label(year_semester_frame, text="개설학기:").grid(row=0, column=2, padx=5, pady=5, sticky="w")
        self.semester_var = tk.StringVar(value="1학기")
        self.semester_combobox = ttk.Combobox(year_semester_frame, 
                                            textvariable=self.semester_var,
                                            values=[option[0] for option in self.semester_options],
                                            state="readonly",
                                            width=12)
        self.semester_combobox.grid(row=0, column=3, padx=5, pady=5, sticky="w")
        self.semester_combobox.bind("<<ComboboxSelected>>", self.on_semester_change)
        
        # 과목코드 입력
        ttk.Label(input_frame, text="과목코드 ex)CLTR0024-001:").grid(row=1, column=0, padx=5, pady=5, sticky="w")
        self.subj_cd_entry = ttk.Entry(input_frame, width=20)
        self.subj_cd_entry.grid(row=1, column=1, padx=5, pady=5, sticky="w")
        
        # 텔레그램 봇 토큰 입력
        ttk.Label(input_frame, text="텔레그램 봇 토큰 (선택):").grid(row=2, column=0, padx=5, pady=5, sticky="w")
        self.bot_token_entry = ttk.Entry(input_frame, width=50)
        self.bot_token_entry.grid(row=2, column=1, padx=5, pady=5, sticky="w")
        
        # 브라우저(Selenium) 프레임
        browser_frame = ttk.LabelFrame(self.root, text="자동 신청 브라우저")
        browser_frame.pack(fill="x", padx=10, pady=5)

        top_row = ttk.Frame(browser_frame)
        top_row.pack(fill="x", padx=5, pady=5)

        self.browser_button = ttk.Button(top_row, text="1. 크롬 열고 로그인",
                                         command=self.open_browser)
        self.browser_button.pack(side="left", padx=5)

        self.browser_status_var = tk.StringVar(value="브라우저: 미실행")
        ttk.Label(top_row, textvariable=self.browser_status_var).pack(side="left", padx=10)

        captcha_row = ttk.Frame(browser_frame)
        captcha_row.pack(fill="x", padx=5, pady=5)

        self.captcha_label = ttk.Label(captcha_row, text="(캡차 대기 중)",
                                       relief="sunken", anchor="center", width=24)
        self.captcha_label.pack(side="left", padx=5)

        ttk.Label(captcha_row, text="캡차 4자리:").pack(side="left", padx=5)
        self.captcha_entry = ttk.Entry(captcha_row, width=8, state="disabled")
        self.captcha_entry.pack(side="left", padx=5)
        self.captcha_entry.bind("<Return>", lambda e: self.submit_captcha())

        self.captcha_button = ttk.Button(captcha_row, text="확인",
                                         command=self.submit_captcha, state="disabled")
        self.captcha_button.pack(side="left", padx=5)

        self.captcha_reload_button = ttk.Button(captcha_row, text="새 캡차",
                                                command=self.reload_captcha, state="disabled")
        self.captcha_reload_button.pack(side="left", padx=5)

        # 상태 표시 프레임
        status_frame = ttk.LabelFrame(self.root, text="현재 상태")
        status_frame.pack(fill="x", padx=10, pady=5)
        
        self.status_var = tk.StringVar(value="준비 완료")
        ttk.Label(status_frame, textvariable=self.status_var).pack(padx=5, pady=5, anchor="w")
        
        # 강의 정보 표시
        self.info_frame = ttk.Frame(status_frame)
        self.info_frame.pack(fill="x", padx=5, pady=5)
        
        self.subj_info_var = tk.StringVar(value="강의 정보: 검색 전")
        ttk.Label(self.info_frame, textvariable=self.subj_info_var).pack(anchor="w")
        
        self.quota_info_var = tk.StringVar(value="수강 정원: 검색 전")
        ttk.Label(self.info_frame, textvariable=self.quota_info_var).pack(anchor="w")
        
        # 로그 창
        log_frame = ttk.LabelFrame(self.root, text="로그")
        log_frame.pack(fill="both", expand=True, padx=10, pady=5)
        
        self.log_text = scrolledtext.ScrolledText(log_frame, height=12)
        self.log_text.pack(fill="both", expand=True, padx=5, pady=5)
        
        # 우클릭 메뉴 추가
        self.create_text_context_menu()
        
        # 버튼 프레임
        button_frame = ttk.Frame(self.root)
        button_frame.pack(fill="x", padx=10, pady=10)
        
        self.start_button = ttk.Button(button_frame, text="크롤링 시작", command=self.start_crawling)
        self.start_button.pack(side="left", padx=5)
        
        self.stop_button = ttk.Button(button_frame, text="중지", command=self.stop_crawling, state="disabled")
        self.stop_button.pack(side="left", padx=5)
        
        self.test_button = ttk.Button(button_frame, text="텔레그램 테스트", command=self.test_telegram)
        self.test_button.pack(side="left", padx=5)
        
        self.clear_button = ttk.Button(button_frame, text="로그 지우기", command=self.clear_log)
        self.clear_button.pack(side="right", padx=5)
    
    def on_semester_change(self, event):
        """학기 선택이 변경되었을 때 호출됩니다."""
        selected_name = self.semester_var.get()
        for name, code in self.semester_options:
            if name == selected_name:
                self.semester_code = code
                self.log(f"개설학기를 '{name}'({code})로 변경했습니다.")
                break
    
    def create_text_context_menu(self):
        """로그 텍스트에 우클릭 컨텍스트 메뉴를 추가합니다."""
        self.text_menu = tk.Menu(self.root, tearoff=0)
        self.text_menu.add_command(label="복사", command=self.copy_text)
        self.text_menu.add_command(label="붙여넣기", command=self.paste_text)
        self.text_menu.add_command(label="잘라내기", command=self.cut_text)
        self.text_menu.add_separator()
        self.text_menu.add_command(label="모두 선택", command=self.select_all_text)
        
        # 마우스 우클릭 이벤트에 메뉴 표시 함수를 바인딩
        self.log_text.bind("<Button-3>", self.show_text_menu)
        
        # 사용자 입력 필드에도 적용
        self.subj_cd_entry.bind("<Button-3>", self.show_entry_menu)
        self.bot_token_entry.bind("<Button-3>", self.show_entry_menu)
        self.year_entry.bind("<Button-3>", self.show_entry_menu)

    def show_text_menu(self, event):
        """마우스 우클릭 위치에 컨텍스트 메뉴를 표시합니다."""
        self.text_menu.post(event.x_root, event.y_root)
    
    def show_entry_menu(self, event):
        """입력 필드에서 우클릭 시 컨텍스트 메뉴를 표시합니다."""
        self.text_menu.post(event.x_root, event.y_root)

    def copy_text(self):
        """선택한 텍스트를 클립보드에 복사합니다."""
        try:
            widget = self.root.focus_get()
            widget.event_generate("<<Copy>>")
        except:
            pass

    def paste_text(self):
        """클립보드의 텍스트를 붙여넣습니다."""
        try:
            widget = self.root.focus_get()
            widget.event_generate("<<Paste>>")
        except:
            pass

    def cut_text(self):
        """선택한 텍스트를 잘라냅니다."""
        try:
            widget = self.root.focus_get()
            widget.event_generate("<<Cut>>")
        except:
            pass

    def select_all_text(self):
        """텍스트를 모두 선택합니다."""
        try:
            widget = self.root.focus_get()
            if isinstance(widget, tk.Text):
                widget.tag_add(tk.SEL, "1.0", tk.END)
                widget.mark_set(tk.INSERT, "1.0")
                widget.see(tk.INSERT)
            elif isinstance(widget, tk.Entry):
                widget.select_range(0, tk.END)
        except:
            pass
    
    def load_settings(self):
        """저장된 설정을 불러옵니다."""
        try:
            if os.path.exists(self.config_file):
                with open(self.config_file, 'r', encoding='utf-8') as f:
                    settings = json.load(f)
                    
                    # 저장된 설정 있으면 입력 필드에 설정
                    if 'bot_token' in settings:
                        self.bot_token_entry.delete(0, tk.END)
                        self.bot_token_entry.insert(0, settings['bot_token'])
                        self.BOT_TOKEN = settings['bot_token']
                    
                    if 'subj_cd' in settings:
                        self.subj_cd_entry.delete(0, tk.END)
                        self.subj_cd_entry.insert(0, settings['subj_cd'])
                        self.subj_cd = settings['subj_cd']
                    
                    if 'year' in settings:
                        self.year_entry.delete(0, tk.END)
                        self.year_entry.insert(0, settings['year'])
                        self.year = settings['year']
                    
                    if 'semester_code' in settings:
                        self.semester_code = settings['semester_code']
                        for name, code in self.semester_options:
                            if code == self.semester_code:
                                self.semester_var.set(name)
                                break
                
                self.log("이전 설정을 불러왔습니다.")
        except Exception as e:
            self.log(f"설정 파일 로드 중 오류 발생: {type(e).__name__}")
    
    def save_settings(self):
        """현재 설정을 파일에 저장합니다."""
        try:
            settings = {
                'bot_token': self.bot_token_entry.get(),
                'subj_cd': self.subj_cd_entry.get().upper(),
                'year': self.year_entry.get(),
                'semester_code': self.semester_code
            }
            
            with open(self.config_file, 'w', encoding='utf-8') as f:
                json.dump(settings, f, ensure_ascii=False, indent=4)
            
            self.log("현재 설정이 저장되었습니다.")
        except Exception as e:
            self.log(f"설정 저장 중 오류 발생: {type(e).__name__}")
    
    def on_closing(self):
        """프로그램 종료 시 호출되는 함수입니다."""
        with self.session_state_lock:
            self.closing = True
            self.browser_generation += 1
            self.browser_ready = False
        self.apply_pending.set()

        # 크롤링 중이면 중지
        if self.running:
            self.stop_crawling()
        
        # 설정 저장
        self.save_settings()

        # 크롬 종료
        with self.driver_lock:
            driver = self.driver
            self.driver = None
            if driver is not None:
                try:
                    driver.quit()
                except Exception:
                    pass

        # 잠금 해제 직후의 신청 기록/진행 중 조회 기록이 logger.close와 경합하지 않게 한다.
        worker = self.thread
        if worker is not None and worker.is_alive():
            worker.join(timeout=2)
            if worker.is_alive():
                self.log("[로그 경고] 진행 중 작업이 종료 대기 시간을 넘었습니다. 마지막 요청/신청 기록은 누락될 수 있습니다.")
        self.log("프로그램 종료: 저장 대기 중인 로그를 정리합니다.")
        if not self.diagnostics.close(timeout=2):
            self._append_gui_log("[로그 경고] 종료 대기 시간 초과: 일부 기록이 저장되지 않을 수 있습니다.")
        # 프로그램 종료
        self.root.destroy()
    
    def log(self, message):
        """발생 스레드에서 시각을 확정하고, 파일 저장과 GUI 표시를 분리한다."""
        line = self._record_log_line(message)
        if line is not None:
            self._publish_gui_log(line)

    def _record_log_line(self, message):
        """파일 큐에는 즉시 넣되 GUI 출력은 호출자가 뒤로 미룰 수 있다."""
        sink = getattr(self, "diagnostics", None)
        if sink is None:
            return None
        sink.register_secrets(self.BOT_TOKEN, self.CHAT_ID)
        return sink.message(message)

    def _defer_log(self, message):
        """빠른 신청 경로용: 파일 기록 후 GUI 출력할 행을 반환한다."""
        line = self._record_log_line(message)
        if line is None:
            # 격리 단위 테스트처럼 파일 logger가 없는 객체에서도 기존 동작을 보존한다.
            self.log(message)
        return line

    def _flush_deferred_logs(self, lines):
        for line in lines:
            if line is not None:
                self._publish_gui_log(line)

    def _publish_gui_log(self, line):
        try:
            if threading.get_ident() == self._gui_thread_id:
                self._append_gui_log(line)
            elif not self.closing:
                try:
                    self._gui_log_queue.put_nowait(line)
                except queue.Full:
                    pass  # 파일 로그는 이미 저장됐으므로 화면만 생략한다.
        except (RuntimeError, tk.TclError):
            pass  # 창 종료 중이어도 이미 큐에 들어간 파일 로그는 유지한다.

    def _drain_gui_logs(self, reschedule=True):
        """메인 스레드에서 작업 로그를 묶어 표시해 감시 스레드를 막지 않는다."""
        for _ in range(200):
            try:
                line = self._gui_log_queue.get_nowait()
            except queue.Empty:
                break
            self._append_gui_log(line)
        if reschedule and not self.closing:
            self.root.after(GUI_LOG_DRAIN_MS, self._drain_gui_logs)

    def _append_gui_log(self, line):
        """Tk 메인 스레드에서만 실행한다. 파일에 다시 기록하지 않는다."""
        self.log_text.insert(tk.END, line + "\n")
        if self.diagnostics.error and not self._diagnostic_error_shown:
            self._diagnostic_error_shown = True
            self.log_text.insert(tk.END, "[로그 경고] 파일 저장 실패: GUI 감시는 계속됩니다. 저장 공간과 권한을 확인하세요.\n")
        self.log_text.see(tk.END)

    def _record_timing(self, trace, outcome, show_gui=True):
        """신청 락 해제 뒤 호출한다. 진단 실패가 신청 판정에 영향을 주지 않는다."""
        sink = getattr(self, "diagnostics", None)
        if sink is None:
            return
        try:
            line = sink.timing(trace.record(outcome))
            if show_gui:
                self._publish_gui_log(line)
            return line
        except Exception:
            sink.error = "시간 기록 처리 실패"
            return None

    @staticmethod
    def _safe_apply_message(status, message):
        # 알림 원문에는 개인정보가 섞일 수 있다. 판정에는 원문을 쓰되 로그는 범주만 남긴다.
        if status == "auth_expired":
            return "로그인 세션 만료 / 재로그인 필요"
        if "초과" in message:
            return "수강인원 초과입니다."
        return {
            "success": "기존 판정 로직에서 성공으로 분류됨",
            "failed": "신청 거절 응답 (원문 저장 안 함)",
            "busy": "서버 혼잡 또는 오류 응답",
            "blocked": "클릭 또는 로딩 단계에서 차단됨",
            "no_button": "신청 버튼을 찾지 못함",
            "session_unavailable": "세션 또는 실행 상태 재확인 필요",
            "stale": "이전 실행의 결과 폐기",
        }.get(status, "결과 미확정 (원문 저장 안 함)")

    @staticmethod
    def _is_capacity_full_message(message):
        compact = "".join(str(message).split())
        return ("수강인원초과" in compact or "수강정원초과" in compact)
    
    def clear_log(self):
        """GUI 표시만 지운다. 이미 저장된 실행 로그는 삭제하지 않는다."""
        self.log_text.delete(1.0, tk.END)
    
    def start_crawling(self):
        """크롤링을 시작합니다."""
        self.subj_cd = self.subj_cd_entry.get().upper()
        self.BOT_TOKEN = self.bot_token_entry.get().strip()
        self.year = self.year_entry.get()

        # 입력값 검증
        if not self.subj_cd:
            messagebox.showerror("오류", "과목코드를 입력해 주세요")
            return

        if not self.year.isdigit() or len(self.year) != 4:
            messagebox.showerror("오류", "개설년도를 올바르게 입력해 주세요 (4자리 숫자)")
            return

        # 로그인할 때 브라우저에 입력한 과목/연도/학기와 감시 조건이 다르면
        # 여석은 A과목에서 보고 B과목 신청 버튼을 누를 수 있으므로 시작을 막는다.
        requested_context = (self.subj_cd, self.year, self.semester_code)
        if self.browser_context is not None and self.browser_context != requested_context:
            messagebox.showerror(
                "브라우저 설정 불일치",
                "현재 자동신청 브라우저의 과목·연도·학기가 입력값과 다릅니다.\n"
                "'크롬 열고 로그인'부터 다시 진행해 주세요."
            )
            return

        # 현재 설정 저장
        self.save_settings()

        # 텔레그램은 선택 사항이다. 토큰이 없으면 알림 없이 감시/신청만 진행한다.
        self.CHAT_ID = ""
        if self.BOT_TOKEN:
            self.log("텔레그램 채팅 ID를 가져오는 중...")
            try:
                self.CHAT_ID = self.get_chat_id(self.BOT_TOKEN)
                self.log("채팅 ID 가져오기 성공 (식별자는 저장하지 않음)")
            except Exception as e:
                self.log(f"채팅 ID 가져오기 실패: {type(e).__name__}")
                if not messagebox.askyesno(
                        "텔레그램 연결 실패",
                        f"채팅 ID를 가져오지 못했습니다.\n{e}\n\n"
                        "알림 없이 그냥 시작할까요?"):
                    return
                self.BOT_TOKEN = ""
                self.log("텔레그램 알림 없이 진행합니다.")
        else:
            self.log("텔레그램 토큰이 없어 알림 없이 진행합니다. (감시/자동신청은 정상 동작)")

        # UI 상태 업데이트
        self.status_var.set("크롤링 중...")
        self.start_button.config(state="disabled")
        self.stop_button.config(state="normal")
        self.subj_cd_entry.config(state="disabled")
        self.bot_token_entry.config(state="disabled")
        self.year_entry.config(state="disabled")
        self.semester_combobox.config(state="disabled")
        
        # 크롤링 스레드 시작
        with self.session_state_lock:
            self.running = True
            self.crawl_generation += 1
            generation = self.crawl_generation
        self.thread = threading.Thread(target=self.crawling_thread, args=(generation,))
        self.thread.daemon = True
        self.thread.start()
    
    def stop_crawling(self):
        """크롤링을 중지합니다."""
        with self.session_state_lock:
            self.running = False
            self.crawl_generation += 1
        self.status_var.set("중지됨")
        self.start_button.config(state="normal")
        self.stop_button.config(state="disabled")
        self.subj_cd_entry.config(state="normal")
        self.bot_token_entry.config(state="normal")
        self.year_entry.config(state="normal")
        self.semester_combobox.config(state="readonly")
        self.log("크롤링이 중지되었습니다.")
    
    def test_telegram(self):
        """텔레그램 봇 연결을 테스트합니다."""
        self.BOT_TOKEN = self.bot_token_entry.get()
        
        if not self.BOT_TOKEN:
            messagebox.showerror("오류", "텔레그램 봇 토큰을 입력해 주세요")
            return
        
        try:
            # 채팅 ID 가져오기
            self.CHAT_ID = self.get_chat_id(self.BOT_TOKEN)
            
            # 테스트 메시지 전송
            message = "테스트 메시지입니다. KNU 수강신청 매크로가 정상적으로 작동 중입니다."
            url = f'https://api.telegram.org/bot{self.BOT_TOKEN}/sendMessage'
            data = {
                'chat_id': self.CHAT_ID,
                'text': message
            }
            
            response = requests.post(url, data=data)
            if response.status_code == 200:
                self.log("텔레그램 테스트 메시지 전송 성공")
                messagebox.showinfo("성공", "텔레그램 테스트 메시지 전송 성공")
                self.save_settings()
                
            else:
                self.log(f"텔레그램 테스트 메시지 전송 실패: HTTP {response.status_code}")
                messagebox.showerror("오류", f"텔레그램 테스트 메시지 전송 실패: {response.text}")
        
        except Exception as e:
            self.log(f"텔레그램 테스트 실패: {type(e).__name__}")
            messagebox.showerror("오류", f"텔레그램 테스트 실패: {e}")
    
    # ------------------------------------------------------------------
    # Selenium: 브라우저 준비 / 캡차 / 자동 신청
    # ------------------------------------------------------------------
    def open_browser(self):
        """크롬을 띄워 로그인하고 강좌번호 입력까지 자동 진행합니다."""
        subj_cd = self.subj_cd_entry.get().upper().strip()
        if not subj_cd:
            messagebox.showerror("오류", "먼저 과목코드를 입력해 주세요 (예: COMP0324-004)")
            return

        year = self.year_entry.get().strip()
        if not year.isdigit() or len(year) != 4:
            messagebox.showerror("오류", "개설년도를 올바르게 입력해 주세요 (4자리 숫자)")
            return
        semester_code = self.semester_code

        # 새 브라우저가 열리면 이전 세대의 캡차/heartbeat 결과는 모두 무효다.
        with self.session_state_lock:
            self.browser_generation += 1
            generation = self.browser_generation
            self.browser_context = (subj_cd, year, semester_code)
            self.browser_ready = False
            self.applied = False
            self.session_expired_notified = False
            self.session_last_ok_monotonic = 0.0
        self.apply_pending.clear()

        self.browser_button.config(state="disabled")
        self.browser_status_var.set("브라우저: 실행 중...")
        threading.Thread(
            target=self._open_browser_worker,
            args=(subj_cd, year, semester_code, generation),
            daemon=True,
            name=f"browser-{generation}",
        ).start()

    def _open_browser_worker(self, subj_cd, year, semester_code, generation):
        new_driver = None
        try:
            env_path = find_env_file(
                self.profile_dir if self.explicit_profile else None)
            if not env_path:
                raise Exception(".env 파일을 찾을 수 없습니다.")
            load_dotenv(env_path, override=True)

            studentno = os.getenv('studentno')
            user_id = os.getenv('id')
            password = os.getenv('password')
            self.diagnostics.register_secrets(studentno, user_id, password)
            if not (studentno and user_id and password):
                raise Exception(".env에 studentno / id / password가 모두 필요합니다.")

            # 감시 대상과 신청 대상이 어긋나지 않도록 GUI 과목코드에서 강좌번호를 만든다.
            classno = subj_cd.replace("-", "")
            self.log(f"크롬 실행 중... (강좌번호: {classno})")

            options = Options()
            options.add_argument('--disable-gpu')

            # 재로그인 시 이전 창을 먼저 정리한다. 다른 세대가 만든 새 창은 건드리지 않는다.
            with self.driver_lock:
                with self.session_state_lock:
                    if generation != self.browser_generation or self.closing:
                        return
                    old_driver = self.driver
                    self.driver = None
                if old_driver is not None:
                    try:
                        old_driver.quit()
                    except Exception:
                        pass

            new_driver = webdriver.Chrome(options=options)
            if generation != self.browser_generation or self.closing:
                new_driver.quit()
                return

            with self.driver_lock:
                with self.session_state_lock:
                    current = generation == self.browser_generation and not self.closing
                    if current:
                        self.driver = new_driver
                if not current:
                    new_driver.quit()
                    return
                new_driver.get(SUGANG_URL)
                sleep(1)

                new_driver.find_element(By.ID, "stdno").send_keys(studentno)
                new_driver.find_element(By.ID, "userId").send_keys(user_id)
                new_driver.find_element(By.ID, "pssrd").send_keys(password)
                new_driver.find_element(By.ID, "btn_login").click()
                sleep(2)

                new_driver.find_element(By.ID, "schSbjetNo").send_keys(classno)

            if generation != self.browser_generation or self.closing:
                return
            self.log("로그인 / 강좌번호 입력 완료. 캡차를 불러옵니다.")
            self.root.after(0, self.browser_status_var.set, "브라우저: 캡차 입력 대기")
            self.reload_captcha(generation)

        except Exception as e:
            with self.driver_lock:
                if self.driver is new_driver:
                    self.driver = None
            if new_driver is not None:
                try:
                    new_driver.quit()
                except Exception:
                    pass
            if generation == self.browser_generation and not self.closing:
                self.browser_ready = False
                self.log(f"브라우저 준비 실패: {type(e).__name__}")
                self.root.after(0, self.browser_status_var.set, "브라우저: 실패")
                self.root.after(0, self._enable_browser_button)

    def _enable_browser_button(self):
        self.browser_button.config(state="normal")

    def reload_captcha(self, generation=None):
        """캡차 이미지를 다시 찍어 GUI에 표시합니다."""
        if generation is None:
            generation = self.browser_generation
        threading.Thread(
            target=self._load_captcha_worker,
            args=(generation,),
            daemon=True,
            name=f"captcha-image-{generation}",
        ).start()

    def _load_captcha_worker(self, generation):
        try:
            sleep(1)  # 캡차 이미지 렌더링 대기
            with self.driver_lock:
                driver = self.driver
                if (generation != self.browser_generation or self.closing
                        or driver is None):
                    return
                png = driver.find_element(By.ID, "schCapcha").screenshot_as_png

            image = Image.open(io.BytesIO(png))
            # 캡차가 작아서 2배 확대해 표시한다.
            image = image.resize((image.width * 2, image.height * 2), Image.LANCZOS)
            if generation == self.browser_generation and not self.closing:
                self.root.after(0, self._show_captcha, image, generation)
        except Exception as e:
            if generation == self.browser_generation and not self.closing:
                self.log(f"캡차 로딩 실패: {type(e).__name__}")

    def _show_captcha(self, image, generation):
        """(메인 스레드 전용) 캡차 이미지를 라벨에 표시하고 입력을 활성화합니다."""
        if generation != self.browser_generation or self.closing:
            return
        self.captcha_photo = ImageTk.PhotoImage(image)  # 참조 유지 필수
        self.captcha_label.config(image=self.captcha_photo, text="")
        self.captcha_entry.config(state="normal")
        self.captcha_button.config(state="normal")
        self.captcha_reload_button.config(state="normal")
        self.captcha_entry.delete(0, tk.END)
        self.captcha_entry.focus_set()

    def submit_captcha(self):
        """입력한 캡차를 제출합니다."""
        if self.driver is None:
            return
        text = self.captcha_entry.get().strip()
        if len(text) != 4:
            messagebox.showerror("오류", "캡차는 정확히 4자리를 입력해야 합니다.")
            return

        self.captcha_button.config(state="disabled")
        generation = self.browser_generation
        threading.Thread(
            target=self._submit_captcha_worker,
            args=(text, generation),
            daemon=True,
            name=f"captcha-submit-{generation}",
        ).start()

    def _submit_captcha_worker(self, text, generation):
        try:
            with self.driver_lock:
                driver = self.driver
                if (generation != self.browser_generation or self.closing
                        or driver is None):
                    return
                context = self.browser_context
                box = driver.find_element(By.ID, "schCapcha2")
                box.clear()
                box.send_keys(text)
                box.send_keys(Keys.ENTER)
                sleep(0.5)
                alert, alert_text = self._peek_alert()
                if alert is not None:
                    alert.accept()

            if alert_text is not None:
                self.log("캡차 인증 실패: 입력값과 브라우저 화면을 확인하세요. (응답 원문 저장 안 함)")
                self.reload_captcha(generation)
                return

            # 캡차 통과 후 조회를 한 번 더 실행해야 '신청' 그리드가 뜬다 (main.py와 동일).
            with self.driver_lock:
                if (generation != self.browser_generation or self.closing
                        or self.driver is not driver):
                    return
                driver.find_element(By.ID, "schSbjetNo").send_keys(Keys.ENTER)
                sleep(1)

            self.root.after(0, self._lock_captcha_ui, generation)
            self.root.after(0, self._show_session_status, generation, driver,
                            "캡차 인증 성공. 서버 로그인 세션을 확인합니다.",
                            "브라우저: 서버 세션 확인 중...")

            if not self._install_session_keepalive(generation, driver, year=context[1],
                                                   semester_code=context[2]):
                self._mark_session_unavailable(
                    generation, driver,
                    "캡차는 통과했지만 서버 세션 확인 기능을 시작하지 못했습니다. "
                    "자동신청을 차단합니다. 크롬 로그인을 다시 진행해 주세요.")
                return

            state = self._wait_for_initial_session_state(generation, driver)
            # 대기 중 재로그인/종료가 일어났다면 None도 새 브라우저 상태에 반영하지 않는다.
            if not self._is_current_browser(generation, driver):
                return
            last_seq = int(state.get('seq', 0)) if isinstance(state, dict) else 0
            if isinstance(state, dict):
                if not self._handle_session_keepalive_state(state, generation, driver, initial=True):
                    return
            else:
                with self.session_state_lock:
                    if not self._is_current_browser(generation, driver):
                        return
                    self.browser_ready = False
                self.root.after(0, self._show_session_status, generation, driver,
                                "서버 세션의 첫 확인이 아직 끝나지 않아 자동신청은 대기합니다. "
                                "백그라운드에서 계속 확인합니다.",
                                "브라우저: 서버 세션 확인 대기")

            if (generation == self.browser_generation and not self.closing
                    and not (isinstance(state, dict)
                             and state.get('status') == 'auth_expired')):
                threading.Thread(
                    target=self._session_keepalive_worker,
                    args=(generation, driver, last_seq),
                    daemon=True,
                    name=f"session-keepalive-{generation}",
                ).start()

        except Exception as e:
            if generation == self.browser_generation and not self.closing:
                self.browser_ready = False
                self.log(f"캡차 처리 중 오류: {type(e).__name__}")
                self.root.after(0, lambda: self.captcha_button.config(state="normal"))

    def _lock_captcha_ui(self, generation):
        if generation != self.browser_generation or self.closing:
            return
        self.captcha_entry.config(state="disabled")
        self.captcha_button.config(state="disabled")
        self.captcha_reload_button.config(state="disabled")
        self.captcha_label.config(image="", text="인증 완료")
        self.captcha_photo = None

    def _session_keepalive_payload(self, year, semester_code):
        """세션 검증 API의 공개 설정값만 만든다. 계정/쿠키는 포함하지 않는다."""
        return {
            "search": {
                "appcrTimeRuleDtlSctcd": SESSION_RULE_CODE,
                "estblYear": year,
                "estblSmstrSctcd": semester_code,
            }
        }

    def _install_session_keepalive_locked(self, generation, driver, year, semester_code):
        """driver_lock을 잡은 상태에서 비차단 fetch 실행기를 설치한다."""
        if (generation != self.browser_generation or self.closing
                or self.driver is not driver):
            return False
        # 명시적으로 차단된 세션은 이전 heartbeat의 늦은 성공 결과로 되살리지 않는다.
        # 새 open_browser()만 이 플래그를 초기화할 수 있다.
        if self.session_expired_notified:
            return False
        payload = self._session_keepalive_payload(year, semester_code)
        driver.execute_script(
            SESSION_KEEPALIVE_INSTALL_SCRIPT,
            SESSION_KEEPALIVE_URL,
            payload,
            SESSION_KEEPALIVE_REQUEST_TIMEOUT * 1000,
            SESSION_LIFETIME * 1000,
        )
        return True

    def _install_session_keepalive(self, generation, driver, year, semester_code):
        try:
            with self.driver_lock:
                return self._install_session_keepalive_locked(
                    generation, driver, year, semester_code
                )
        except Exception:
            # WebDriver 예외 원문에는 URL 등 불필요한 정보가 섞일 수 있어 기록하지 않는다.
            return False

    def _read_session_keepalive_state(self, generation, driver):
        try:
            with self.driver_lock:
                if (generation != self.browser_generation or self.closing
                        or self.driver is not driver):
                    return None
                state = driver.execute_script(SESSION_KEEPALIVE_STATE_SCRIPT)
                return state if isinstance(state, dict) else None
        except Exception:
            return None

    def _wait_for_initial_session_state(self, generation, driver):
        """최초 fetch는 브라우저에서 돌리고, 정제된 결과만 짧게 폴링한다."""
        deadline = monotonic() + SESSION_KEEPALIVE_REQUEST_TIMEOUT + 3
        while monotonic() < deadline:
            if generation != self.browser_generation or self.closing:
                return None
            state = self._read_session_keepalive_state(generation, driver)
            if state and int(state.get("seq", 0)) > 0:
                return state
            sleep(0.1)
        return None

    def _is_current_browser(self, generation, driver):
        with self.session_state_lock:
            return (generation == self.browser_generation and not self.closing
                    and self.driver is driver)

    def _show_session_status(self, generation, driver, message, browser_status, terminal=False):
        """메인 스레드에서 실행할 때도 세대를 확인해 오래된 UI 갱신을 버린다."""
        with self.session_state_lock:
            if (not self._is_current_browser(generation, driver)
                    or self.session_expired_notified != terminal):
                return
            self.log(message)
            self.browser_status_var.set(browser_status)
            if terminal or self.applied:
                self._enable_browser_button()

    def _handle_session_keepalive_state(self, state, generation, driver, initial=False):
        """정제된 heartbeat 상태를 만료 차단과 원자적으로 반영한다."""
        block_reason = None
        with self.session_state_lock:
            if (not self._is_current_browser(generation, driver)
                    or self.session_expired_notified):
                return False

            status = state.get("status")
            if status == "ok":
                # 절전 중 이미 끝난 응답을 복귀 후 읽어도 새 검증으로 세지 않는다.
                checked_at = float(state.get("checkedAt", 0) or 0)
                now_ms = datetime.datetime.now().timestamp() * 1000
                response_age = max(0.0, (now_ms - checked_at) / 1000)
                if checked_at <= 0 or checked_at > now_ms + 30000 or response_age >= SESSION_SAFE_AGE:
                    block_reason = ("서버 세션 확인 결과가 오래되었거나 확인 시각이 유효하지 않습니다. "
                                    "자동신청을 차단했으니 다시 로그인해 주세요.")
                else:
                    was_ready = self.browser_ready
                    self.session_last_ok_monotonic = monotonic() - response_age
                    self.browser_ready = True
                    message = ("캡차 인증 및 서버 세션 검증 성공! "
                               "5분마다 세션을 확인하며 여석이 나면 자동 신청합니다."
                               if initial or not was_ready else
                               "서버 로그인 세션 유지 확인 성공. (다음 확인: 5분 후)")
                    browser_status = "브라우저: 신청 준비 완료 / 세션 정상"
            elif status == "auth_expired":
                block_reason = ("서버가 로그인 만료를 응답했습니다. "
                                "자동신청을 차단했으니 다시 로그인해 주세요.")
            else:
                age = (monotonic() - self.session_last_ok_monotonic
                       if self.session_last_ok_monotonic else None)
                failures = int(state.get("consecutiveFailures", 0) or 0)
                if (not self.session_last_ok_monotonic
                        and failures >= SESSION_INITIAL_FAILURE_LIMIT):
                    block_reason = ("서버 로그인 세션을 3회 연속 검증하지 못했습니다. "
                                    "자동신청을 차단했으니 다시 로그인해 주세요.")
                elif age is not None and age >= SESSION_SAFE_AGE:
                    block_reason = ("서버 세션을 15분 동안 검증하지 못했습니다. 안전을 위해 "
                                    "자동신청을 차단했으니 다시 로그인해 주세요.")
                elif initial or not self.browser_ready:
                    message = ("캡차 인증은 성공했지만 서버 로그인 세션 검증이 일시 실패했습니다. "
                               "검증 성공 전까지 자동신청은 대기하며 30초 뒤 재시도합니다.")
                    browser_status = "브라우저: 세션 검증 재시도 중 / 신청 대기"
                else:
                    message = "서버 세션 유지 확인이 일시 실패했습니다. 30초 뒤 재시도합니다."
                    browser_status = "브라우저: 신청 준비 완료 / 세션 재확인 중"

        # 상태 락을 해제한 뒤에만 Selenium에 접근한다 (락 순서 역전 방지).
        if block_reason:
            self._mark_session_unavailable(generation, driver, block_reason)
            return False
        self.root.after(0, self._show_session_status,
                        generation, driver, message, browser_status)
        return True

    def _mark_session_unavailable(self, generation, driver, message):
        """현재 브라우저만 1회 차단하고 공개 강좌 감시는 계속 둔다."""
        with self.session_state_lock:
            if (not self._is_current_browser(generation, driver)
                    or self.session_expired_notified):
                return
            self.session_expired_notified = True
            self.browser_ready = False

        # 진행 중 heartbeat가 있으면 중단한다. 신청 쪽 락을 기다리지는 않는다.
        if self.driver_lock.acquire(blocking=False):
            try:
                if self.driver is driver and generation == self.browser_generation:
                    driver.execute_script(SESSION_KEEPALIVE_PAUSE_SCRIPT, True)
            except Exception:
                pass
            finally:
                self.driver_lock.release()

        self.root.after(0, self._show_session_status,
                        generation, driver, message, "브라우저: 재로그인 필요", True)
        threading.Thread(
            target=self._notify_session_unavailable,
            daemon=True,
            name=f"session-alert-{generation}",
        ).start()

    def _notify_session_unavailable(self):
        """세션 문제를 알리되 토큰/쿠키/계정정보나 서버 원문은 기록하지 않는다."""
        if self.BOT_TOKEN and self.CHAT_ID:
            try:
                requests.post(
                    f"https://api.telegram.org/bot{self.BOT_TOKEN}/sendMessage",
                    data={
                        "chat_id": self.CHAT_ID,
                        "text": ("[세션 확인 필요]\n수강신청 로그인 세션을 확인할 수 없어 "
                                 "자동신청이 차단되었습니다. 다시 로그인해 주세요."),
                    },
                    timeout=(2, 5),
                )
            except Exception:
                pass
        if winsound is not None:
            try:
                for _ in range(3):
                    winsound.Beep(1400, 250)
                    sleep(0.15)
            except Exception:
                pass

    def _session_keepalive_worker(self, generation, driver, last_seq):
        """5분 주기를 관리한다. Selenium 락이 바쁘면 즉시 양보한다."""
        webdriver_failures = 0

        while generation == self.browser_generation and not self.closing:
            sleep(SESSION_KEEPALIVE_WATCHDOG_INTERVAL)
            if not self._is_current_browser(generation, driver) or self.session_expired_notified:
                return
            if self.apply_pending.is_set():
                continue

            if not self.driver_lock.acquire(blocking=False):
                continue

            state = None
            page_state_lost = False
            command_failed = False
            try:
                if (generation != self.browser_generation or self.closing
                        or self.driver is not driver or self.apply_pending.is_set()):
                    continue

                state = driver.execute_script(SESSION_KEEPALIVE_STATE_SCRIPT)
                if not isinstance(state, dict):
                    # F5/페이지 이동 뒤에는 신청 그리드와 캡차가 그대로라는 보장이 없다.
                    # 학생정보 API만 재설치해 ready를 되살리지 말고 재로그인을 요구한다.
                    page_state_lost = True
                    state = None
                elif not state.get("inFlight"):
                    status = state.get("status")
                    checked_at = int(state.get("checkedAt", 0) or 0)
                    interval = (SESSION_KEEPALIVE_INTERVAL
                                if status == "ok" else SESSION_KEEPALIVE_RETRY_INTERVAL)
                    now_ms = int(datetime.datetime.now().timestamp() * 1000)
                    due = checked_at == 0 or now_ms - checked_at >= interval * 1000
                    if status != "auth_expired" and due:
                        driver.execute_script(SESSION_KEEPALIVE_RUN_SCRIPT)
            except Exception:
                command_failed = True
            finally:
                self.driver_lock.release()

            if command_failed:
                webdriver_failures += 1
                if webdriver_failures >= 3:
                    self._mark_session_unavailable(
                        generation,
                        driver,
                        "크롬 창 또는 로그인 페이지를 확인할 수 없습니다. "
                        "자동신청을 차단했으니 다시 로그인해 주세요.",
                    )
                    return
                continue

            webdriver_failures = 0
            if page_state_lost:
                self._mark_session_unavailable(
                    generation,
                    driver,
                    "수강신청 페이지의 새로고침 또는 이동을 감지했습니다. 캡차와 신청 "
                    "화면을 다시 준비하기 위해 크롬 로그인을 다시 진행해 주세요.",
                )
                return

            if isinstance(state, dict):
                seq = int(state.get("seq", 0) or 0)
                if seq > last_seq:
                    last_seq = seq
                    if not self._handle_session_keepalive_state(
                            state, generation, driver, initial=False):
                        return

    def _finish_browser_session(self, generation, driver, crawl_generation):
        """신청 성공 뒤 더는 필요 없는 heartbeat를 끝내고 다음 실행을 준비한다."""
        with self.session_state_lock:
            if (not self._is_current_browser(generation, driver)
                    or self.session_expired_notified or not self.running
                    or self.crawl_generation != crawl_generation):
                return False
            self.applied = True
            self.browser_generation += 1
            finished_generation = self.browser_generation
            self.browser_ready = False
        if self.driver_lock.acquire(blocking=False):
            try:
                if driver is not None and self._is_current_browser(finished_generation, driver):
                    driver.execute_script(SESSION_KEEPALIVE_PAUSE_SCRIPT, True)
            except Exception:
                pass
            finally:
                self.driver_lock.release()
        self.root.after(0, self._show_session_status, finished_generation, driver,
                        "신청이 완료되어 서버 세션 유지 확인을 종료합니다.",
                        "브라우저: 신청 완료 / 세션 유지 종료")
        return True

    def _peek_alert(self):
        """알림창이 있으면 (alert, text), 없으면 (None, None).

        driver_lock을 이미 잡은 상태에서만 호출한다 (중첩 획득 시 데드락).
        """
        try:
            # switch_to.alert 속성은 내부 확인용 alert.text를 한 번 읽은 뒤 반환한다.
            # Alert를 직접 만들면 팝업마다 같은 WebDriver 왕복을 중복하지 않는다.
            alert = Alert(self.driver)
            return alert, alert.text
        except Exception:
            return None, None

    def _wait_alert(self, timeout):
        """팝업이 뜰 때까지 최대 timeout초 기다린다. (driver_lock 보유 상태에서 호출)

        고정 sleep으로는 서버가 늦게 띄우는 결과 팝업을 놓치기 때문에 폴링한다.
        """
        deadline = monotonic() + timeout
        while True:
            alert, text = self._peek_alert()
            if alert is not None:
                return alert, text
            if monotonic() >= deadline:
                return None, None
            sleep(ALERT_POLL_INTERVAL)

    def _wait_progress_modal(self):
        """로딩 오버레이가 사라질 때까지 기다린다. (driver_lock 보유 상태에서 호출)

        이 오버레이가 떠 있는 동안 '신청'을 클릭하면
        ElementClickInterceptedException이 발생한다.
        """
        deadline = monotonic() + PROGRESS_MODAL_TIMEOUT
        while monotonic() < deadline:
            try:
                modal = self.driver.find_element(By.ID, PROGRESS_MODAL_ID)
                if not modal.is_displayed():
                    return True
            except Exception:
                return True  # 오버레이 자체가 없으면 통과
            sleep(0.2)
        return False

    def _is_registered(self):
        """'삭제' 버튼이 보이면 이미 신청된 상태다. (driver_lock 보유 상태에서 호출)

        존재 여부만 확인하며, 절대 클릭하지 않는다.
        """
        try:
            self.driver.find_element(By.XPATH, REGISTERED_XPATH)
            return True
        except Exception:
            return False

    def _press_enter(self, times, trace=None):
        """팝업이 뜨기를 기다렸다가 엔터로 넘기기를 times회 반복하고 문구들을 돌려준다.

        driver_lock을 이미 잡은 상태에서만 호출한다.
        """
        texts = []
        for i in range(times):
            # 마지막 한 번은 잔여 팝업만 짧게 확인한다.
            budget = ALERT_WAIT_LAST if i == times - 1 else ALERT_WAIT_EACH
            alert, text = self._wait_alert(budget)
            if alert is None:
                break  # 더 이상 뜰 팝업이 없다
            texts.append(text)
            confirmation = "신청하시겠습니까" in "".join(text.split())
            decisive = any(k in text for k in DECISIVE_KEYWORDS)
            if trace is not None:
                if confirmation:
                    trace.mark("confirmation_seen")
                if decisive:
                    # 결과창을 닫기 전, 클라이언트가 결과 문구를 관측한 시각.
                    trace.mark("result_seen")
            try:
                alert.accept()
                if trace is not None:
                    if confirmation:
                        trace.mark("confirmation_accepted")
                    if decisive:
                        trace.mark("result_dismissed")
            except Exception:
                pass
            # 결과가 확정되면 남은 엔터를 낭비하지 않는다.
            if decisive:
                break
            sleep(ENTER_INTERVAL)
        return texts

    def _application_allowed(self, generation, driver, crawl_generation):
        with self.session_state_lock:
            return (self._is_current_browser(generation, driver)
                    and self.running and crawl_generation == self.crawl_generation
                    and self.browser_ready and not self.applied
                    and not self.session_expired_notified
                    and self.session_last_ok_monotonic > 0
                    and monotonic() - self.session_last_ok_monotonic < SESSION_SAFE_AGE)

    def try_apply(self, browser_generation, driver, crawl_generation, trace=None,
                  show_timing_gui=True):
        """모든 반환 경로를 계측하되, 파일 큐 전송은 Selenium 락 해제 후 수행한다."""
        if trace is None:
            trace = TimingTrace("apply", getattr(self, "subj_cd", ""))
        trace.mark("attempt_started")
        outcome = "error"
        try:
            result = self._try_apply_once(browser_generation, driver, crawl_generation, trace)
            outcome = result[0]
            return result
        finally:
            trace.mark("attempt_finished")
            trace.gui_timing_line = self._record_timing(
                trace, outcome, show_gui=show_timing_gui)

    def _try_apply_once(self, browser_generation, driver, crawl_generation, trace):
        """'신청' 클릭 -> 엔터 3회로 한 번 시도하고 (상태, 메시지)를 반환합니다.

        상태: success / auth_expired / failed / busy / blocked / no_button / unknown
        예외를 밖으로 던지지 않는다 (감시 스레드가 죽으면 안 되므로).
        """
        # 세션 watchdog이 Selenium 락을 먼저 잡지 않도록 락 대기 전부터 표시한다.
        self.apply_pending.set()
        trace.mark("lock_wait_started")
        self.driver_lock.acquire()
        trace.mark("lock_acquired")
        attempt_token = object()
        scheduled_token = None
        try:
            if not self._is_current_browser(browser_generation, driver):
                return "stale", "이전 브라우저의 신청 작업을 폐기합니다."
            if not self._application_allowed(browser_generation, driver, crawl_generation):
                return "session_unavailable", "자동신청 준비 상태 또는 세션을 다시 확인해야 합니다."

            try:
                # 이미 시작된 heartbeat fetch도 취소해 신청 요청에 서버 자원을 양보한다.
                trace.mark("keepalive_pause_started")
                driver.execute_script(SESSION_KEEPALIVE_PAUSE_SCRIPT, True)
            except Exception:
                pass
            finally:
                trace.mark("keepalive_pause_finished")

            # 이전 시도의 로딩 오버레이가 남아 있으면 클릭이 가로채인다.
            trace.mark("modal_wait_started")
            try:
                modal_ready = self._wait_progress_modal()
            finally:
                trace.mark("modal_wait_finished")
            if not modal_ready:
                return "blocked", "로딩 오버레이가 사라지지 않았습니다."

            try:
                # 제출 시작 경계까지 상태를 직렬화하고, 느릴 수 있는 클릭은 락 밖에서
                # 실행한다. 이후 중지는 이미 시작한 요청이 아닌 후속 시도/결과를 차단한다.
                with self.session_state_lock:
                    if not self._application_allowed(browser_generation, driver, crawl_generation):
                        return "session_unavailable", "신청 직전에 세션 또는 실행 상태가 변경되었습니다."
                self.apply_committed = attempt_token
                trace.mark("click_started")
                try:
                    scheduled_token = driver.execute_script(
                        SCHEDULE_APPLY_CLICK_SCRIPT, APPLY_XPATH)
                    scheduled = bool(scheduled_token)
                finally:
                    trace.mark("click_finished")
            except Exception as e:
                # 클릭 차단/요소 갱신 등은 다음 회차에서 다시 시도한다.
                return "blocked", f"클릭 실패: {type(e).__name__}"

            if not scheduled:
                # 정상 신청 경로에서는 불필요한 '삭제' XPath 조회를 생략한다.
                # 신청 링크가 없을 때만 이미 완료된 상태인지 확인한다.
                if self._is_registered():
                    trace.mark("result_seen")
                    return "success", "이미 신청 완료 상태입니다 ('삭제' 버튼 확인)"
                return "no_button", "'신청' 버튼이 화면에 없습니다."

            texts = []
            try:
                texts = self._press_enter(ENTERS_PER_ATTEMPT, trace=trace)
            finally:
                # 예약 이벤트가 실행되지 않은 채 팝업 대기가 끝난 경우, 락을 풀기 전에
                # 취소해 뒤늦은 클릭이나 '삭제'로 변한 링크 클릭을 막는다.
                if scheduled_token and not texts:
                    try:
                        driver.execute_script(
                            CANCEL_APPLY_CLICK_SCRIPT, scheduled_token)
                    except Exception:
                        pass
        finally:
            with self.session_state_lock:
                if self.apply_committed is attempt_token:
                    self.apply_committed = None
            # 재개는 현재 세대를 재검증한 watchdog만 한다. 여기서 Selenium 호출로
            # 상태 락을 오래 점유하거나, 이미 차단된 heartbeat를 다시 켜지 않는다.
            self.driver_lock.release()
            self.apply_pending.clear()

        joined = " | ".join(texts) if texts else "팝업 없음"

        # 판정 순서가 중요하다: 실패 신호를 먼저 걸러낸 뒤에 성공을 본다.
        if any(any(k in t for k in AUTH_EXPIRED_KEYWORDS) for t in texts):
            return "auth_expired", joined
        if any(any(k in t for k in FAIL_KEYWORDS) for t in texts):
            return "failed", joined
        if any(any(k in t for k in BUSY_KEYWORDS) for t in texts):
            return "busy", joined
        if any(any(k in t for k in SUCCESS_KEYWORDS) for t in texts):
            return "success", joined

        # 문구로 판단이 안 되면 버튼 상태로 최종 확인한다.
        with self.driver_lock:
            if not self._is_current_browser(browser_generation, driver):
                return "stale", "이전 브라우저의 신청 결과를 폐기합니다."
            if self._is_registered():
                trace.mark("result_seen")
                return "success", f"{joined} (버튼이 '삭제'로 바뀜)"

        return "unknown", joined

    def run_apply_loop(self, subj, generation, lookup_trace=None,
                       leading_log_lines=None):
        """여석 감지 후 최대 횟수까지 빠르게 직렬 신청한다."""
        with self.session_state_lock:
            browser_generation, driver = self.browser_generation, self.driver
        # Tk 호출은 Windows에서 작업 스레드를 잠시 멈출 수 있다. 파일 큐에는 즉시
        # 남기고 화면 출력은 첫 신청(또는 짧은 재시도 묶음)이 끝난 뒤 수행한다.
        deferred_logs = list(leading_log_lines or ())
        deferred_logs.append(
            self._defer_log(f"여석 감지 -> 자동 신청 시작! (최대 {MAX_APPLY_ATTEMPTS}회)"))
        capacity_full = False
        attempts_done = 0
        burst_started = monotonic()

        for attempt in range(1, MAX_APPLY_ATTEMPTS + 1):
            if attempt > 1 and monotonic() - burst_started >= APPLY_BURST_TIMEOUT:
                break
            if not self._application_allowed(browser_generation, driver, generation):
                self._flush_deferred_logs(deferred_logs)
                return

            apply_trace = TimingTrace("apply", subj["crseNo"], parent=lookup_trace)
            status, message = self.try_apply(
                browser_generation, driver, generation, trace=apply_trace,
                show_timing_gui=False,
            )
            attempts_done = attempt
            timing_line = getattr(apply_trace, "gui_timing_line", None)
            if timing_line is not None:
                deferred_logs.append(timing_line)
            # 신청 응답을 기다리는 동안 중지/재시작됐다면 이전 실행의 결과를 폐기한다.
            with self.session_state_lock:
                if (not self.running or generation != self.crawl_generation
                        or not self._is_current_browser(browser_generation, driver)
                        or self.session_expired_notified):
                    self._flush_deferred_logs(deferred_logs)
                    return
            deferred_logs.append(self._defer_log(
                f"[신청 {attempt}/{MAX_APPLY_ATTEMPTS}] {status} - "
                f"{self._safe_apply_message(status, message)}"))

            if status in ("auth_expired", "session_unavailable"):
                self._flush_deferred_logs(deferred_logs)
                self._mark_session_unavailable(
                    browser_generation,
                    driver,
                    "신청을 계속할 수 없는 로그인 세션 상태입니다. "
                    "자동신청을 차단했으니 다시 로그인해 주세요.",
                )
                self.root.after(0, self.status_var.set, "로그인 세션 만료 / 감시는 계속")
                return

            if status == "success":
                self._flush_deferred_logs(deferred_logs)
                if not self._finish_browser_session(browser_generation, driver, generation):
                    return
                self.log("수강신청 성공! 감시를 중지합니다.")
                self.root.after(0, self.status_var.set, "수강신청 성공!")
                self.root.after(0, self._stop_crawling_if_current, generation)
                self.notify_success(subj, message)
                return

            if status == "no_button":
                self._flush_deferred_logs(deferred_logs)
                self.log("'신청' 버튼이 없습니다. 감시 모드로 돌아갑니다.")
                self.root.after(0, self.status_var.set, "크롤링 중...")
                return

            if self._is_capacity_full_message(message):
                # 공개 조회와 실제 신청 서버의 반영 시점 차이를 짧은 순차 재시도로
                # 흡수한다. 병렬 요청이나 무제한 반복은 하지 않는다.
                capacity_full = True
            elif status == "failed":
                # 학점·시간표·자격 등 결정적인 거절은 반복해도 결과가 바뀌지 않는다.
                self._flush_deferred_logs(deferred_logs)
                self.log("반복으로 해결되지 않는 신청 거절입니다. 감시 모드로 돌아갑니다.")
                self.root.after(0, self.status_var.set, "크롤링 중...")
                return

            if (attempt < MAX_APPLY_ATTEMPTS
                    and monotonic() - burst_started < APPLY_BURST_TIMEOUT):
                self.countdown_ui(CLICK_INTERVAL)

        if capacity_full:
            deferred_logs.append(self._defer_log(
                f"수강인원 초과 응답을 포함해 {attempts_done}회 시도했습니다. "
                "감시 모드로 돌아갑니다."))
        else:
            deferred_logs.append(self._defer_log(
                f"{attempts_done}회 시도했지만 실패했습니다. 감시 모드로 돌아갑니다."))
        self._flush_deferred_logs(deferred_logs)
        self.root.after(0, self.status_var.set, "크롤링 중...")

    def _stop_crawling_if_current(self, generation):
        """늦게 실행된 성공 콜백이 새로 시작한 감시를 중지하지 않게 한다."""
        if self.running and generation == self.crawl_generation:
            self.stop_crawling()

    def notify_success(self, subj, message):
        """성공 시 텔레그램 알림 + 비프음. (토큰이 없으면 비프음만)"""
        if self.BOT_TOKEN and self.CHAT_ID:
            try:
                text = f"\n[신청 성공!]\n{subj['sbjetNm']}({subj['crseNo']})\n{message}"
                requests.post(f'https://api.telegram.org/bot{self.BOT_TOKEN}/sendMessage',
                              data={'chat_id': self.CHAT_ID, 'text': text}, timeout=API_TIMEOUT)
            except Exception as e:
                self.log(f"성공 알림 전송 실패: {type(e).__name__}")

        if winsound is not None:
            for _ in range(5):
                winsound.Beep(2000, 500)
                sleep(0.2)

    def crawling_thread(self, generation):
        """한 번의 감시 실행에서 연결을 재사용하는 스레드 진입점입니다."""
        with requests.Session() as crawl_session:
            self._crawling_loop(generation, crawl_session)

    def _crawling_loop(self, generation, crawl_session):
        """중지된 이전 실행이 새 실행과 겹치지 않도록 세대를 확인합니다."""
        while self.running and generation == self.crawl_generation:
            lookup_trace = TimingTrace("lookup", self.subj_cd)
            try:
                subj = self.crawling(self.subj_cd, self.year, self.semester_code,
                                     crawl_session, trace=lookup_trace)
                # HTTP 응답을 기다리는 동안 중지/재시작됐다면 결과를 폐기한다.
                if not self.running or generation != self.crawl_generation:
                    return
                if subj:
                    vacancy = subj['attlcPrscpCnt'] - subj['appcrCnt']
                    if vacancy > 0:
                        # 실제 감지 시각은 어떤 부가 작업보다 먼저 잡는다.
                        lookup_trace.mark("vacancy_detected")
                    changed = self.std != subj['appcrCnt']
                    prev_count = self.std
                    self.std = subj['appcrCnt']

                    # 여석 유무는 인원 변동과 무관하게 매 주기 확인한다.
                    # (시작하자마자 자리가 비어 있는 경우도 놓치지 않기 위함)
                    if vacancy > 0:
                        vacancy_line = self._defer_log(
                            f"빈 자리 발생! 정원: {subj['attlcPrscpCnt']}, "
                            f"신청: {subj['appcrCnt']}, 여석: {vacancy}명")
                        should_notify = changed and (
                            self.std < prev_count or prev_count == 0)

                        # 절전/네트워크 중단 뒤 15분 넘게 서버 검증이 없었다면, 20분
                        # 만료 세션으로 신청하는 일을 막고 공개 여석 감시만 계속한다.
                        if (self.browser_ready and self.session_last_ok_monotonic
                                and monotonic() - self.session_last_ok_monotonic
                                >= SESSION_SAFE_AGE):
                            self._mark_session_unavailable(
                                self.browser_generation,
                                self.driver,
                                "서버 세션의 마지막 정상 확인 후 15분이 지났습니다. "
                                "자동신청을 차단했으니 다시 로그인해 주세요.",
                            )

                        if self.browser_ready and not self.applied:
                            vacancy_key = (
                                generation, self.browser_generation,
                                subj['attlcPrscpCnt'], subj['appcrCnt'],
                            )
                            if vacancy_key != getattr(self, "last_apply_vacancy_key", None):
                                self.last_apply_vacancy_key = vacancy_key
                                self.run_apply_loop(
                                    subj, generation, lookup_trace=lookup_trace,
                                    leading_log_lines=[vacancy_line],
                                )
                            else:
                                self._flush_deferred_logs([vacancy_line])
                        elif not self.browser_ready:
                            self._flush_deferred_logs([vacancy_line])
                            self.log("브라우저가 준비되지 않아 자동 신청은 건너뜁니다. (알림만 전송)")
                        else:
                            self._flush_deferred_logs([vacancy_line])

                        # 화면 갱신과 Telegram 작업은 첫 신청 및 짧은 재시도 묶음 뒤에
                        # 수행한다. 네트워크 전송 자체도 별도 스레드이며, 성공했다면
                        # notify_success가 있으므로 중복 여석 알림은 생략한다.
                        self.root.after(0, self.update_ui_with_subject, subj)
                        if should_notify and not self.applied:
                            threading.Thread(
                                target=self.req,
                                kwargs=dict(subj),
                                daemon=True,
                                name="telegram-vacancy",
                            ).start()
                    elif changed:
                        self.last_apply_vacancy_key = None
                        self.root.after(0, self.update_ui_with_subject, subj)
                        self.log(f"정원이 찼습니다. 정원: {subj['attlcPrscpCnt']}, 신청: {subj['appcrCnt']}")
                    else:
                        self.last_apply_vacancy_key = None
                        self.log(f"변화 없음. 정원: {subj['attlcPrscpCnt']}, 신청: {subj['appcrCnt']}")
                
                # 조회 간격만큼 대기
                self.countdown_ui(POLL_INTERVAL)

            except Exception as e:
                self.log(f"ERROR: {type(e).__name__}")
                self.countdown_ui(POLL_INTERVAL)
            finally:
                # 클릭까지의 경로에서는 시간만 수집한다. 조회 기록 직렬화는 신청 뒤에.
                self._record_timing(
                    lookup_trace, getattr(lookup_trace, "outcome", "error"),
                    show_gui="vacancy_detected" in lookup_trace.marks,
                )
    
    def update_ui_with_subject(self, subj):
        """과목 정보로 UI를 업데이트합니다."""
        self.subj_info_var.set(f"강의 정보: {subj['sbjetNm']} ({subj['crseNo']}) - {subj['totalPrfssNm']} 교수님")
        self.quota_info_var.set(f"수강 정원: {subj['attlcPrscpCnt']}명 중 {subj['appcrCnt']}명 신청 (여석: {subj['attlcPrscpCnt'] - subj['appcrCnt']}명)")
    
    def countdown_ui(self, t):
        """UI 업데이트를 차단하지 않고 카운트다운합니다. (소수점 초 지원)"""
        # 0.1초 미만도 실제로 기다리며, 긴 값은 잘게 나눠 중지 반응성을 유지한다.
        remaining = max(0.0, float(t))
        while remaining > 1e-9:
            if not self.running:
                break
            chunk = min(0.1, remaining)
            sleep(chunk)
            remaining -= chunk
    
    def get_chat_id(self, token):
        """텔레그램 봇의 getUpdates API를 호출하여 가장 최근 채팅 ID를 가져옵니다."""
        url = f'https://api.telegram.org/bot{token}/getUpdates'
        response = requests.get(url)
        updates = response.json()
        
        if updates['ok'] and updates['result']:
            # 가장 최근 업데이트에서 chat_id 가져오기
            latest_update = updates['result'][-1]
            chat_id = latest_update['message']['chat']['id']
            return str(chat_id)
        else:
            raise Exception("채팅 ID를 가져올 수 없습니다. 봇에게 먼저 메시지를 보내주세요.")
    
    def req(self, **sub):
        """텔레그램으로 알림을 보냅니다. (토큰이 없으면 조용히 건너뜁니다)"""
        if not self.BOT_TOKEN or not self.CHAT_ID:
            return
        try:
            message = '\n[중요!]\n' + sub['sbjetNm'] + '(' + sub['crseNo'] + ')' + '\n정원 ' + str(sub['attlcPrscpCnt'] - sub['appcrCnt']) + '명 발생!!\nsugang.knu.ac.kr'
            
            url = f'https://api.telegram.org/bot{self.BOT_TOKEN}/sendMessage'
            data = {
                'chat_id': self.CHAT_ID,
                'text': message
            }
            
            response = requests.post(url, data=data, timeout=(2, 5))
            response.raise_for_status()
            self.log(f"텔레그램 알림 전송 완료: {message}")
        except Exception as e:
            self.log(f"ERROR: 텔레그램 메시지 전송 실패! {type(e).__name__}")
    
    def crawling(self, code, year, semester_code, session=None, trace=None):
        """새로운 API를 사용하여 과목 정보를 크롤링합니다."""
        owns_trace = trace is None
        if trace is None:
            trace = TimingTrace("lookup", code)
        trace.mark("lookup_started")
        trace.outcome = "not_found"
        try:
            self.log(f"크롤링 시작: 과목코드={code}, 연도={year}, 학기={semester_code}")
            
            # API 엔드포인트
            url = "https://knuin.knu.ac.kr/public/web/stddm/lsspr/syllabus/lectPlnInqr/selectListLectPlnInqr"
            
            # 요청 헤더
            headers = {
                'Accept': 'application/json, text/javascript, */*; q=0.01',
                'Content-Type': 'application/json',
                'Origin': 'https://knuin.knu.ac.kr',
                'Referer': 'https://knuin.knu.ac.kr/public/stddm/lectPlnInqr.knu',
                'User-Agent': 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/136.0.0.0 Safari/537.36',
                'X-Requested-With': 'XMLHttpRequest',
                'isAjax': 'true'
            }
            
            # 과목 코드가 'XXXX-YYY' 형식인지 확인 (분반이 포함된 경우)
            if '-' in code:
                sbjet_cd, sbjet_dvnno = code.split('-')
            else:
                sbjet_cd = code
                sbjet_dvnno = None
            
            data = {
                "search": {
                    "estblYear": year,
                    "estblSmstrSctcd": semester_code,
                    "sbjetCd": sbjet_cd,
                    "sbjetNm": "",
                    "crgePrfssNm": "",
                    "sbjetRelmCd": "",
                    "sbjetSctcd": "",
                    "estblDprtnCd": "",
                    "rmtCrseYn": "",
                    "rprsnLctreLnggeSctcd": "",
                    "flplnCrseYn": "",
                    "pstinNtnnvRmtCrseYn": "",
                    "dgGbDstrcRmtCrseYn": "",
                    "sugrdEvltnYn": "",
                    "prctsExrmnYn": "",
                    "gubun": "01",
                    "isApi": "Y",
                    "contents": sbjet_cd,
                    "lctreLnggeSctcd": "ko",
                }
            }
            
            # API 호출 (서버 측 간헐적 500은 재시도로 흡수)
            http = session if session is not None else requests
            for attempt in range(API_RETRIES):
                request_timing = trace.request_started(attempt + 1)
                try:
                    response = http.post(url, headers=headers, json=data, timeout=API_TIMEOUT)
                except Exception:
                    trace.request_finished(request_timing, error=True)
                    raise
                else:
                    trace.request_finished(request_timing, http_status=response.status_code)
                if response.status_code == 200:
                    if attempt > 0:
                        self.log(f"서버 일시 오류 -> {attempt + 1}번째 시도에서 복구됨")
                    break
                if attempt < API_RETRIES - 1:
                    sleep(API_RETRY_DELAY)

            # 응답 확인
            if response.status_code == 200:
                trace.mark("json_started")
                try:
                    result = response.json()
                finally:
                    trace.mark("json_finished")
                
                if result["success"] and result["data"] and len(result["data"]) > 0:
                    # 정확히 일치하는 crseNo 찾기
                    for subject_data in result["data"]:
                        # 분반이 지정된 경우 정확히 일치하는 과목만 찾고, 
                        # 그렇지 않으면 과목 코드만 일치하면 첫 번째 결과 반환
                        if (sbjet_dvnno and subject_data['crseNo'] == code) or \
                            (not sbjet_dvnno and subject_data['sbjetCd'] == sbjet_cd):
                            
                            self.log(f"과목 정보 찾음: {subject_data['sbjetNm']} ({subject_data['crseNo']})")
                            
                            # 과목 상세 정보 추출하여 반환
                            subject = {
                                'sbjetNm': subject_data['sbjetNm'],                # 과목명
                                'crseNo': subject_data['crseNo'],                  # 과목번호 (코드-분반)
                                'sbjetCd': subject_data['sbjetCd'],                # 과목코드
                                'sbjetDvnno': subject_data['sbjetDvnno'],          # 분반
                                'crdit': subject_data['crdit'],                    # 학점
                                'totalPrfssNm': subject_data['totalPrfssNm'],      # 교수명
                                'attlcPrscpCnt': int(subject_data['attlcPrscpCnt']), # 수강정원
                                'appcrCnt': int(subject_data['appcrCnt']),         # 신청인원
                                'lssnsTimeInfo': subject_data['lssnsTimeInfo'],    # 강의시간
                                'lctrmInfo': subject_data['lctrmInfo']             # 강의실 정보
                            }
                            trace.outcome = "found"
                            return subject
                    
                    self.log(f"과목 코드({code})에 대한 정보가 없습니다.")
                else:
                    # 더 이상 결과가 없음
                    self.log(f"과목을 찾을 수 없습니다: {code}")
                return None
            else:
                trace.outcome = "error"
                self.log(f"API 요청 실패({API_RETRIES}회 재시도 후): {response.status_code} - 다음 주기에 다시 시도합니다.")
                return None
                
        except Exception as e:
            trace.outcome = "error"
            self.log(f"크롤링 중 오류 발생: {type(e).__name__}")
            return None
        finally:
            trace.mark("lookup_finished")
            if owns_trace:
                self._record_timing(trace, trace.outcome, show_gui=False)

if __name__ == "__main__":
    root = tk.Tk()
    app = KNUMacroApp(root)
    root.mainloop()
