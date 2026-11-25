"""Set up the local Windows environment and open the existing GUI."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import venv


ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "source"
ENVIRONMENT = SOURCE / ".venv"
PYTHON = ENVIRONMENT / "Scripts" / "python.exe"
PYTHON_WINDOW = ENVIRONMENT / "Scripts" / "pythonw.exe"
REQUIREMENTS = SOURCE / "requirements.txt"
INSTALLED_REQUIREMENTS = ENVIRONMENT / "installed-requirements.txt"
ACCOUNT_TEMPLATE = ROOT / "accounts" / "계정설정_예시.txt"


def prepare_environment():
    required = REQUIREMENTS.read_bytes()
    if not (PYTHON.is_file() and PYTHON_WINDOW.is_file()):
        print("이 PC에 프로그램 전용 Python 환경을 만드는 중입니다.", flush=True)
        venv.create(ENVIRONMENT, with_pip=True)

    if not INSTALLED_REQUIREMENTS.is_file() or INSTALLED_REQUIREMENTS.read_bytes() != required:
        print("필요한 패키지를 설치하는 중입니다. 첫 실행에는 시간이 걸릴 수 있습니다.", flush=True)
        subprocess.run(
            [PYTHON, "-m", "pip", "--disable-pip-version-check", "install", "-r", REQUIREMENTS],
            check=True,
        )
        subprocess.run(
            [PYTHON, "-B", "-c", "import tkinter, requests, selenium, PIL, dotenv"],
            check=True,
        )
        INSTALLED_REQUIREMENTS.write_bytes(required)


def account_is_ready(account_file):
    result = subprocess.run(
        [
            PYTHON, "-B", "-c",
            "from dotenv import dotenv_values; import sys; "
            "fields = dotenv_values(sys.argv[1]); "
            "sys.exit(0 if all((fields.get(name) or '').strip() "
            "for name in ('studentno', 'id', 'password')) else 1)",
            account_file,
        ],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )
    return result.returncode == 0


def edit_account(account_file):
    print("메모장에 학번, 아이디, 비밀번호를 입력하고 Ctrl+S로 저장하세요.")
    print("그런 다음 이 창을 닫고 01_시작.py를 다시 열어 주세요.", flush=True)
    subprocess.Popen(["notepad.exe", account_file])
    wait_to_close()


def wait_to_close():
    try:
        input("\nEnter를 누르면 이 안내 창을 닫습니다. ")
    except EOFError:
        pass


def main():
    parser = argparse.ArgumentParser(description="수강신청 도우미 시작")
    parser.add_argument("--account", choices=("1", "2"), default="1")
    account = parser.parse_args().account

    if os.name != "nt" or sys.version_info < (3, 11):
        raise RuntimeError("Windows와 Python 3.11 이상이 필요합니다. 00_먼저읽기.txt를 확인하세요.")

    profile = ROOT / "accounts" / f"account{account}"
    account_file = profile / ".env"
    profile.mkdir(parents=True, exist_ok=True)
    if not account_file.exists():
        with account_file.open("xb") as target:
            target.write(ACCOUNT_TEMPLATE.read_bytes())
        edit_account(account_file)
        return

    prepare_environment()
    if not account_is_ready(account_file):
        print("계정 설정에 비어 있거나 읽을 수 없는 항목이 있습니다.")
        edit_account(account_file)
        return

    environment = os.environ.copy()
    environment["KNU_PROFILE_DIR"] = str(profile)
    environment["KNU_ACCOUNT_LABEL"] = f"{account}번 계정"
    subprocess.Popen([PYTHON_WINDOW, "-B", SOURCE / "knu_gui.py"], cwd=ROOT, env=environment)


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, subprocess.CalledProcessError) as exc:
        print(f"\n프로그램을 시작하지 못했습니다. {exc}")
        print("인터넷 연결과 Python 설치 상태를 확인한 뒤 다시 실행하세요.")
        wait_to_close()
        sys.exit(1)
