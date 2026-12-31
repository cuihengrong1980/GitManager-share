import base64
import csv
import ctypes
import getpass
import hashlib
import hmac
import json
import os
import queue
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
import time
import tkinter as tk
import traceback
import urllib.error
import urllib.parse
import urllib.request
import uuid
from datetime import datetime
from pathlib import Path
from tkinter import filedialog, messagebox, ttk
if os.name == "nt":
    from ctypes import wintypes


# Windows：GUI（无控制台）进程直接 spawn git 这类控制台程序时，
# 子进程初始化控制台会失败并以 0xC000013A/0xC0000142 退出，
# 需要 CREATE_NO_WINDOW 避免创建/关联控制台。
CREATE_NO_WINDOW = 0x08000000 if os.name == "nt" else 0
CREATE_NEW_PROCESS_GROUP = 0x00000200 if os.name == "nt" else 0

# 提示文字统一使用深色加粗字体
HINT_FONT = ("Microsoft YaHei UI", 9, "bold")
HINT_COLOR = "#1a1a1a"


APP_NAME = "工程 Git 版本管理"
APP_VERSION = "V1.1"

APP_DIR = (
    Path(sys.executable).resolve().parent
    if getattr(sys, "frozen", False)
    else Path(__file__).resolve().parent
)
SAFETY_PREFIX = "safety/"
LOG_PATH = APP_DIR / "git_gui.log"
STATE_PATH = APP_DIR / "git_gui_state.json"
REMOTE_TOKEN_PATH = APP_DIR / "git_remote_token.txt"
REMOTE_CONFIG_PATH = APP_DIR / "git_remote_config.json"
REMOTE_SECRETS_PATH = APP_DIR / "git_remote_secrets.dat"
SECURITY_CONFIG_PATH = APP_DIR / "security_config.json"
AUDIT_LOG_PATH = APP_DIR / "audit_log.jsonl"
PROJECTS_REGISTRY_PATH = APP_DIR / "projects_registry.json"
DEFAULT_PROJECT_GROUP = "默认分组"
TEMP_REMOTE_CONFIG = None
_GIT_SUPPORTS_CONFIG_ENV = None
_KNOWN_SECRET_TOKENS = set()
_SESSION_ROLE = "member"
_SESSION_OPERATOR = ""
WORKSPACE_ROOT = None
ROOT = None
GIT_EXECUTABLE = None
ACTIVE_DOWNLOAD = None
DOWNLOAD_CANCEL_EVENT = None
LAST_DOWNLOAD_TARGET = None
LAST_DOWNLOAD_REPO = None
LAST_DOWNLOAD_PLATFORM = None

# 远端备份支持的平台配置
PLATFORM_SPECS = {
    "gitee": {
        "label": "Gitee（码云）",
        "host": "gitee.com",
        "user_api": "https://gitee.com/api/v5/user?access_token={token}",
        "repo_api": "https://gitee.com/api/v5/repos/{owner}/{repo}?access_token={token}",
        "create_api": "https://gitee.com/api/v5/user/repos",
        "list_api": "https://gitee.com/api/v5/user/repos?access_token={token}&per_page=100&type=all&sort=updated",
    },
    "github": {
        "label": "GitHub",
        "host": "github.com",
        "user_api": "https://api.github.com/user",
        "repo_api": "https://api.github.com/repos/{owner}/{repo}",
        "create_api": "https://api.github.com/user/repos",
        "list_api": "https://api.github.com/user/repos?per_page=100&affiliation=owner,collaborator,organization_member",
    },
    "codeup": {
        "label": "阿里云效 Codeup",
        "host": "codeup.aliyun.com",
        "api_base": "https://openapi-rdc.aliyuncs.com",
        "user_api": "https://openapi-rdc.aliyuncs.com/oapi/v1/platform/user",
        "orgs_api": "https://openapi-rdc.aliyuncs.com/oapi/v1/platform/organizations",
    },
}

CODEUP_REGIONS = [
    ("中心版（ID/自动）", ""),
    ("上海（cn-shanghai）", "cn-shanghai"),
    ("杭州（cn-hangzhou）", "cn-hangzhou"),
    ("北京（cn-beijing）", "cn-beijing"),
    ("深圳（cn-shenzhen）", "cn-shenzhen"),
    ("成都（cn-chengdu）", "cn-chengdu"),
    ("香港（cn-hongkong）", "cn-hongkong"),
]
CODEUP_REGION_LABEL_TO_CODE = {label: code for label, code in CODEUP_REGIONS}
CODEUP_REGION_CODE_TO_LABEL = {code: label for label, code in CODEUP_REGIONS if code}


def format_app_title(detail=None):
    title = f"{APP_NAME} {APP_VERSION}"
    return f"{title} - {detail}" if detail else title


def list_projects(workspace=None):
    base_dir = Path(workspace) if workspace is not None else WORKSPACE_ROOT
    if base_dir is None or not base_dir.is_dir():
        return []
    excluded = {"__pycache__", "build", "dist"}
    return sorted(
        (
            path
            for path in base_dir.iterdir()
            if path.is_dir()
            and not path.name.startswith(".")
            and path.name not in excluded
        ),
        key=lambda path: path.name.casefold(),
    )


def _read_json_file(path, default):
    try:
        data = json.loads(Path(path).read_text(encoding="utf-8-sig"))
        return data
    except (OSError, ValueError, TypeError):
        return default


def _write_json_atomic(path, data):
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    temp_path = target.with_name(f".{target.name}.{os.getpid()}.{time.time_ns()}.tmp")
    try:
        temp_path.write_text(
            json.dumps(data, ensure_ascii=False, indent=2),
            encoding="utf-8",
        )
        os.replace(temp_path, target)
    except OSError:
        try:
            temp_path.unlink(missing_ok=True)
        except OSError:
            pass
        raise


def load_state():
    data = _read_json_file(STATE_PATH, {})
    return data if isinstance(data, dict) else {}


def save_state(state):
    try:
        _write_json_atomic(STATE_PATH, state)
    except OSError:
        pass


def load_last_project():
    return load_state().get("last_project")


def load_selected_project():
    state = load_state()
    selected = state.get("selected_project")
    if selected:
        path = Path(selected)
        if path.is_dir():
            return path.resolve()
    workspace = state.get("workspace")
    last_project = state.get("last_project")
    if workspace and last_project:
        legacy = Path(workspace) / last_project
        if legacy.is_dir():
            return legacy.resolve()
    return None


def save_selected_project(path):
    state = load_state()
    project = Path(path).resolve()
    state["selected_project"] = str(project)
    state["last_project"] = project.name
    state["workspace"] = str(project.parent)
    save_state(state)


def save_last_project(name):
    state = load_state()
    state["last_project"] = name
    if WORKSPACE_ROOT is not None:
        state["workspace"] = str(WORKSPACE_ROOT)
    save_state(state)


def save_workspace(path):
    global WORKSPACE_ROOT
    WORKSPACE_ROOT = Path(path).resolve()
    state = load_state()
    state["workspace"] = str(WORKSPACE_ROOT)
    save_state(state)


def resolve_initial_workspace():
    selected_project = load_selected_project()
    if selected_project is not None:
        return selected_project.parent.resolve()
    saved = load_state().get("workspace")
    if saved:
        saved_path = Path(saved)
        if saved_path.is_dir():
            return saved_path.resolve()
    candidates = (
        APP_DIR.parent / "projects",
        APP_DIR / "projects",
        APP_DIR,
    )
    for candidate in candidates:
        if candidate.is_dir() and list_projects(candidate):
            return candidate.resolve()
    return None


def set_active_project(path):
    global ROOT
    ROOT = Path(path).resolve() if path is not None else None


def find_git_executable():
    global GIT_EXECUTABLE
    if GIT_EXECUTABLE is not None:
        return GIT_EXECUTABLE

    found = shutil.which("git")
    candidates = []
    if found:
        candidates.append(Path(found))

    roots = {APP_DIR, WORKSPACE_ROOT, ROOT}
    for root in (item for item in roots if item is not None):
        root = Path(root)
        candidates.extend(
            (
                root / "tools" / "git" / "cmd" / "git.exe",
                root / "Git" / "cmd" / "git.exe",
            )
        )
        if root.is_dir():
            candidates.extend(root.glob("*/git/cmd/git.exe"))

    if ROOT is not None:
        project = Path(ROOT)
        parent = project.parent
        candidates.extend(
            (
                parent / f"{project.name}_downloads" / "git" / "cmd" / "git.exe",
                parent / f"{project.name}_portable" / "git" / "cmd" / "git.exe",
            )
        )
        candidates.extend(parent.glob("*_downloads/git/cmd/git.exe"))

    candidates.extend(
        (
            Path(os.environ.get("ProgramFiles", "")) / "Git" / "cmd" / "git.exe",
            Path(os.environ.get("ProgramFiles(x86)", "")) / "Git" / "cmd" / "git.exe",
            Path(os.environ.get("LocalAppData", "")) / "Programs" / "Git" / "cmd" / "git.exe",
        )
    )

    for candidate in candidates:
        if candidate.is_file():
            GIT_EXECUTABLE = str(candidate)
            return GIT_EXECUTABLE
    return None


WORKSPACE_ROOT = resolve_initial_workspace()


def get_current_head(retries=8):
    commands = (
        ("rev-parse", "--verify", "HEAD"),
        ("rev-parse", "HEAD"),
        ("log", "-1", "--format=%H"),
    )
    for attempt in range(retries + 1):
        for command in commands:
            result = run_git(*command, check=False)
            lines = result.stdout.strip().splitlines()
            if result.returncode == 0 and lines and lines[0].strip():
                return lines[0].strip()
        if attempt < retries:
            time.sleep(0.15 * (attempt + 1))
    return None


class GitError(RuntimeError):
    pass


class RemoteConflictError(GitError):
    """远端存在比本地更新或分叉的提交，默认禁止强制覆盖。"""
    pass


class DownloadStoppedError(RuntimeError):
    pass


def run_git(*args, check=True, input_text=None, env=None, retries=0):
    git_executable = find_git_executable()
    if git_executable is None:
        error = GitError(
            "找不到 Git。请安装 Git，或将便携版 Git 放到工程目录下的 tools\\git。"
        )
        if check:
            raise error
        return subprocess.CompletedProcess(["git", *args], 1, "", str(error))

    for attempt in range(retries + 1):
        try:
            result = subprocess.run(
                [git_executable, *args],
                cwd=ROOT,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                input=input_text,
                env=env,
                creationflags=CREATE_NO_WINDOW,
            )
        except OSError as exc:
            if check:
                raise GitError(f"无法启动 Git：{exc}") from exc
            result = subprocess.CompletedProcess([git_executable, *args], 1, "", str(exc))
        detail = (result.stderr or result.stdout).strip()
        transient = "index.lock" in detail or "Another git process" in detail
        if result.returncode == 0 or not transient or attempt == retries:
            break
        time.sleep(0.2 * (attempt + 1))
    if check and result.returncode != 0:
        raise GitError(
            detail
            or f"Git 命令失败：git {' '.join(args)}（退出码 {result.returncode}，目录 {ROOT}）"
        )
    return result


def ensure_log_file():
    try:
        LOG_PATH.parent.mkdir(parents=True, exist_ok=True)
        LOG_PATH.touch(exist_ok=True)
    except OSError:
        pass


def log_event(context):
    try:
        LOG_PATH.parent.mkdir(parents=True, exist_ok=True)
        safe_context = _scrub_secrets(str(context))
        with LOG_PATH.open("a", encoding="utf-8") as log_file:
            log_file.write(f"[{datetime.now().strftime('%Y-%m-%d %H:%M:%S')}] {safe_context}\n")
    except OSError:
        pass


def log_error(context, error):
    try:
        LOG_PATH.parent.mkdir(parents=True, exist_ok=True)
        safe_context = _scrub_secrets(str(context))
        safe_trace = _scrub_secrets(
            "".join(traceback.format_exception(type(error), error, error.__traceback__))
        )
        with LOG_PATH.open("a", encoding="utf-8") as log_file:
            log_file.write(f"[{datetime.now().strftime('%Y-%m-%d %H:%M:%S')}] {safe_context}\n")
            log_file.write(safe_trace)
            log_file.write("\n")
    except OSError:
        pass


def is_repo():
    result = run_git("rev-parse", "--show-toplevel", check=False, retries=3)
    if result.returncode != 0 or not result.stdout.strip():
        return False
    try:
        return Path(result.stdout.strip()).resolve() == ROOT.resolve()
    except OSError:
        return False


def initialize_repo():
    run_git("init", "-b", "main")
    ensure_identity()
    _exclude_tool_files()


TOOL_EXCLUDED_FILES = (
    "git_remote_token.txt",
    "git_remote_config.json",
    "git_remote_secrets.dat",
    "security_config.json",
    "projects_registry.json",
    "audit_log.jsonl",
    "git_gui_state.json",
    "git_gui.log",
)


def _exclude_tool_files():
    """把工具自身的运行时文件加入仓库本地 ignore，避免令牌等被提交。"""
    try:
        git_dir = ROOT / ".git"
        if not git_dir.is_dir():
            return
        exclude_path = git_dir / "info" / "exclude"
        lines = exclude_path.read_text(encoding="utf-8").splitlines() if exclude_path.exists() else []
        added = False
        for name in TOOL_EXCLUDED_FILES:
            if name not in lines:
                lines.append(name)
                added = True
        if added:
            exclude_path.parent.mkdir(parents=True, exist_ok=True)
            exclude_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    except OSError:
        pass


def git_add_all(retries=0):
    run_git("add", "--all", retries=retries)
    for name in (
        "git_remote_token.txt",
        "git_remote_config.json",
        "git_remote_secrets.dat",
        "security_config.json",
        "projects_registry.json",
        "audit_log.jsonl",
    ):
        run_git(
            "rm",
            "--cached",
            "--ignore-unmatch",
            "--quiet",
            name,
            check=False,
        )


def ensure_identity():
    name = run_git("config", "user.name", check=False).stdout.strip()
    email = run_git("config", "user.email", check=False).stdout.strip()
    if not name:
        run_git("config", "user.name", "Git GUI")
    if not email:
        run_git("config", "user.email", "git-gui@local")


def get_status():
    if not is_repo():
        return "尚未初始化 Git 仓库。点击“创建备份”可自动初始化。"
    result = run_git("status", "--short", "--branch", check=False, retries=5)
    text = result.stdout.strip()
    if text:
        return text
    if result.returncode != 0:
        detail = (result.stderr or result.stdout).strip()
        return f"读取 Git 状态失败：{detail or f'退出码 {result.returncode}'}"
    return "工作区没有变化"


def get_versions():
    if not is_repo():
        return []
    result = run_git(
        "log",
        "--date=iso-strict",
        "--pretty=format:%H%x1f%aI%x1f%s%x1f%b%x1e",
        check=False,
        retries=5,
    )
    if result.returncode != 0:
        return []

    versions = []
    for record in result.stdout.split("\x1e"):
        fields = record.strip("\r\n").split("\x1f")
        if len(fields) < 4:
            continue
        commit, date, subject, body = fields[:4]
        status_info = "未填写"
        for line in body.splitlines():
            if line.startswith("技术状态："):
                status_info = line.removeprefix("技术状态：").strip()
                break
        versions.append(
            {
                "commit": commit,
                "date": date,
                "subject": subject,
                "body": body.strip(),
                "status": status_info,
            }
        )
    return versions


def commit_backup(description, status_info):
    if not is_repo():
        initialize_repo()
    ensure_identity()
    _exclude_tool_files()

    git_add_all(retries=5)
    now = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    message = (
        f"备份：{description.strip() or '工程备份'}\n\n"
        f"技术状态：{status_info.strip() or '未填写'}\n"
        f"日期：{now}"
    )
    run_git("commit", "--allow-empty", "-m", message, retries=5)
    return get_current_head() or "已提交"


def create_safety_branch():
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    branch = f"{SAFETY_PREFIX}{stamp}"
    run_git("branch", branch)
    return branch


def restore_commit(commit):
    if not is_repo():
        raise GitError("当前目录还不是 Git 仓库。")

    ensure_identity()
    _exclude_tool_files()
    git_add_all()
    staged = run_git("diff", "--cached", "--quiet", check=False)
    if staged.returncode != 0:
        run_git(
            "commit",
            "-m",
            f"恢复前自动备份：{datetime.now().strftime('%Y-%m-%d %H:%M:%S')}",
        )

    safety_branch = create_safety_branch()
    run_git("reset", "--hard", commit)
    return safety_branch


def recreate_commit(original, tree, parent):
    metadata = run_git(
        "show",
        "-s",
        "--format=%an%x00%ae%x00%aI%x00%cn%x00%ce%x00%cI%x00%B",
        original,
    ).stdout.split("\x00", 6)
    if len(metadata) != 7:
        raise GitError(f"无法读取版本信息：{original[:12]}")

    (
        author_name,
        author_email,
        author_date,
        committer_name,
        committer_email,
        committer_date,
        message,
    ) = metadata
    env = os.environ.copy()
    env.update(
        {
            "GIT_AUTHOR_NAME": author_name,
            "GIT_AUTHOR_EMAIL": author_email,
            "GIT_AUTHOR_DATE": author_date,
            "GIT_COMMITTER_NAME": committer_name,
            "GIT_COMMITTER_EMAIL": committer_email,
            "GIT_COMMITTER_DATE": committer_date,
        }
    )
    args = ["commit-tree", tree]
    if parent:
        args.extend(["-p", parent])
    return run_git(*args, input_text=message, env=env).stdout.strip()


def delete_all_git_refs():
    refs = run_git("for-each-ref", "--format=%(refname)", check=False).stdout.splitlines()
    deleted = 0
    for ref in refs:
        if ref:
            run_git("update-ref", "-d", ref, check=False)
            deleted += 1
    return deleted


def prune_git_objects():
    run_git("reflog", "expire", "--expire=now", "--all", check=False)
    run_git("gc", "--prune=now", check=False)


def delete_version(commit):
    if not is_repo():
        raise GitError("当前目录还不是 Git 仓库。")

    target = run_git("rev-parse", "--verify", f"{commit}^{{commit}}").stdout.strip()
    history = run_git("rev-list", "--first-parent", "--reverse", "HEAD").stdout.split()
    if target not in history:
        raise GitError("所选版本不在当前分支的版本历史中。")

    remaining_history = [old_commit for old_commit in history if old_commit != target]
    if not remaining_history:
        run_git("read-tree", "--empty")
        delete_all_git_refs()
        run_git("symbolic-ref", "HEAD", "refs/heads/main")
        prune_git_objects()
        remove_local_repo_metadata()
        return None

    ensure_identity()
    _exclude_tool_files()
    git_add_all()
    staged = run_git("diff", "--cached", "--quiet", check=False)
    if staged.returncode != 0:
        run_git(
            "commit",
            "-m",
            f"删除版本前自动备份：{datetime.now().strftime('%Y-%m-%d %H:%M:%S')}",
        )
        history = run_git("rev-list", "--first-parent", "--reverse", "HEAD").stdout.split()

    new_parent = None
    new_head = None
    for old_commit in history:
        if old_commit == target:
            continue
        tree = run_git("rev-parse", f"{old_commit}^{{tree}}").stdout.strip()
        new_head = recreate_commit(old_commit, tree, new_parent)
        new_parent = new_head

    run_git("reset", "--mixed", new_head)
    run_git("update-ref", "refs/remotes/origin/main", new_head, check=False)
    prune_git_objects()
    return new_head


def delete_all_local_versions():
    if not is_repo():
        raise GitError("当前目录还不是 Git 仓库。")

    run_git("read-tree", "--empty")
    ref_count = delete_all_git_refs()
    run_git("symbolic-ref", "HEAD", "refs/heads/main")
    prune_git_objects()
    remove_local_repo_metadata()
    return ref_count


def remove_local_repo_metadata():
    if ROOT is None:
        return
    git_dir = ROOT / ".git"
    if not git_dir.exists():
        return
    remove_tree_quiet(git_dir)
    if git_dir.exists():
        raise GitError(f"无法删除本地仓库元数据：{git_dir}")


# ---------- 远端备份（Gitee / GitHub） ----------
def _to_bool(value, default=None):
    if isinstance(value, bool):
        return value
    if value is None:
        return default
    text = str(value).strip().lower()
    if text in ("1", "true", "yes", "on"):
        return True
    if text in ("0", "false", "no", "off"):
        return False
    return default


def normalize_remote_config(config):
    source = config if isinstance(config, dict) else {}
    normalized = {}
    for platform in PLATFORM_SPECS:
        raw = source.get(platform)
        entry = dict(raw) if isinstance(raw, dict) else {}
        token = str(entry.get("token") or "").strip()
        entry["token"] = token
        entry["enabled"] = bool(token)
        if platform == "gitee":
            enterprise = str(entry.get("enterprise") or "").strip()
            entry["enterprise"] = enterprise
            entry["backup_personal"] = _to_bool(
                entry.get("backup_personal"), bool(token)
            )
            entry["backup_enterprise"] = _to_bool(
                entry.get("backup_enterprise"), bool(enterprise)
            )
        elif platform == "codeup":
            entry["enterprise"] = ""
            entry["org_id"] = parse_codeup_org_value(entry.get("org_id"))
            entry["clone_user"] = str(entry.get("clone_user") or "").strip()
            entry["clone_password"] = str(entry.get("clone_password") or "").strip()
            entry["backup"] = _to_bool(entry.get("backup"), bool(token))
        else:
            entry["enterprise"] = ""
            entry["owner"] = parse_github_owner_value(entry.get("owner"))
            entry["backup"] = _to_bool(entry.get("backup"), bool(token))
        normalized[platform] = entry
    return normalized


def parse_codeup_org_value(value):
    text = str(value or "").strip()
    if not text:
        return ""
    if "://" in text:
        parsed = urllib.parse.urlparse(text)
        host = parsed.netloc.split("@")[-1].strip().lower()
        path = parsed.path.strip("/")
        if host and host not in ("codeup.aliyun.com", "devops.aliyun.com", "openapi-rdc.aliyuncs.com"):
            return f"https://{host}"
        return path.split("/", 1)[0].strip() if path else ""
    stripped = text.strip("/")
    first = stripped.split("/", 1)[0].strip()
    low = first.lower()
    if low in ("codeup.aliyun.com", "devops.aliyun.com", "openapi-rdc.aliyuncs.com"):
        parts = stripped.split("/", 1)
        return parts[1].split("/", 1)[0].strip() if len(parts) > 1 else ""
    if "." in first:
        return f"https://{low}"
    return first


def compose_codeup_org_value(org_input, region_code=""):
    """把组织短名 + 地域代码组合为地域版地址；直接粘贴网址或填中心版 ID 时原样解析。"""
    text = str(org_input or "").strip()
    if not text:
        return ""
    if "://" in text or "." in text.split("/", 1)[0]:
        return parse_codeup_org_value(text)
    region = str(region_code or "").strip().lower()
    if not region:
        return parse_codeup_org_value(text)
    short = text.strip("/").split("/", 1)[0].strip().lower()
    if not short:
        return ""
    if short.endswith(f"-{region}"):
        return f"https://{short}.devops.aliyuncs.com"
    return f"https://{short}-{region}.devops.aliyuncs.com"


def split_codeup_org_for_ui(org_val):
    """把已保存的 Codeup 组织值拆回 (短名/原值, 地域下拉标签) 便于界面回显。"""
    default_label = CODEUP_REGIONS[0][0]
    text = str(org_val or "").strip()
    if not text:
        return "", default_label
    match = re.fullmatch(
        r"https?://([a-z0-9-]+)-(cn-[a-z]+)\.devops\.aliyuncs\.com/?",
        text,
        flags=re.IGNORECASE,
    )
    if match:
        short, region = match.group(1), match.group(2).lower()
        if region in CODEUP_REGION_CODE_TO_LABEL:
            return short, CODEUP_REGION_CODE_TO_LABEL[region]
    return text, default_label


def _codeup_is_region_base(org_val):
    text = str(org_val or "").strip().lower()
    return text.startswith("https://") or text.startswith("http://")


def _codeup_repos_base_url(org_val):
    if _codeup_is_region_base(org_val):
        return f"{str(org_val).rstrip('/')}/oapi/v1/codeup/repositories"
    org_q = urllib.parse.quote(str(org_val), safe="")
    return f"{PLATFORM_SPECS['codeup']['api_base']}/oapi/v1/codeup/organizations/{org_q}/repositories"


def _codeup_user_url(org_val=None):
    if _codeup_is_region_base(org_val):
        return f"{str(org_val).rstrip('/')}/oapi/v1/platform/user"
    try:
        cfg_org = parse_codeup_org_value((load_remote_config().get("codeup") or {}).get("org_id"))
        if _codeup_is_region_base(cfg_org):
            return f"{cfg_org.rstrip('/')}/oapi/v1/platform/user"
    except Exception:
        pass
    return PLATFORM_SPECS["codeup"]["user_api"]


def parse_github_owner_value(value):
    text = str(value or "").strip()
    if not text:
        return ""
    if "://" in text:
        parsed = urllib.parse.urlparse(text)
        text = parsed.path
    text = text.strip("/")
    if text.lower().startswith("github.com/"):
        text = text.split("/", 1)[1].strip("/")
    return text.split("/", 1)[0].strip()


def parse_remote_token_text(text):
    raw = {
        platform: {
            "token": "",
            "enterprise": "",
            "owner": "",
            "org_id": "",
            "clone_user": "",
            "clone_password": "",
        }
        for platform in PLATFORM_SPECS
    }
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        key = None
        value = ""
        for separator in ("=", ":", "："):
            if separator in line:
                key, value = line.split(separator, 1)
                break
        if key is None:
            continue
        key = key.strip().lower()
        value = value.strip().strip('"').strip("'")
        if key in PLATFORM_SPECS:
            raw[key]["token"] = value
        elif key == "gitee_enterprise":
            raw["gitee"]["enterprise"] = value
        elif key == "gitee_backup_personal":
            raw["gitee"]["backup_personal"] = _to_bool(value)
        elif key == "gitee_enterprise_backup":
            raw["gitee"]["backup_enterprise"] = _to_bool(value)
        elif key == "github_owner":
            raw["github"]["owner"] = value
        elif key == "github_backup":
            raw["github"]["backup"] = _to_bool(value)
        elif key in ("codeup_org", "codeup_org_id"):
            raw["codeup"]["org_id"] = value
        elif key == "codeup_clone_user":
            raw["codeup"]["clone_user"] = value
        elif key == "codeup_clone_password":
            raw["codeup"]["clone_password"] = value
        elif key == "codeup_backup":
            raw["codeup"]["backup"] = _to_bool(value)
        elif key.endswith("_enterprise"):
            platform = key[: -len("_enterprise")]
            if platform in PLATFORM_SPECS:
                raw[platform]["enterprise"] = value
    return normalize_remote_config(raw)


# ==================== 令牌安全存储（Windows DPAPI / 临时模式） ====================


def _remember_secret_tokens(config):
    if not isinstance(config, dict):
        return
    for platform in PLATFORM_SPECS:
        entry = config.get(platform) or {}
        for field in ("token", "clone_password"):
            secret = str(entry.get(field) or "").strip()
            if secret:
                _KNOWN_SECRET_TOKENS.add(secret)


class _DATA_BLOB(ctypes.Structure):
    if os.name == "nt":
        _fields_ = [
            ("cbData", wintypes.DWORD),
            ("pbData", ctypes.POINTER(ctypes.c_char)),
        ]


def _dpapi_supported():
    return os.name == "nt"


def _dpapi_protect(raw_bytes):
    if not _dpapi_supported():
        raise GitError("当前系统不支持 Windows DPAPI 本地加密，请勾选“仅本次运行临时使用令牌”。")
    crypt32 = ctypes.windll.crypt32
    kernel32 = ctypes.windll.kernel32
    crypt32.CryptProtectData.argtypes = [
        ctypes.POINTER(_DATA_BLOB),
        wintypes.LPCWSTR,
        ctypes.POINTER(_DATA_BLOB),
        ctypes.c_void_p,
        ctypes.c_void_p,
        wintypes.DWORD,
        ctypes.POINTER(_DATA_BLOB),
    ]
    crypt32.CryptProtectData.restype = wintypes.BOOL
    kernel32.LocalFree.argtypes = [ctypes.c_void_p]
    kernel32.LocalFree.restype = ctypes.c_void_p

    buf = ctypes.create_string_buffer(raw_bytes, len(raw_bytes))
    in_blob = _DATA_BLOB(len(raw_bytes), ctypes.cast(buf, ctypes.POINTER(ctypes.c_char)))
    out_blob = _DATA_BLOB()
    # CRYPTPROTECT_UI_FORBIDDEN = 0x1，默认 CurrentUser 作用域
    ok = crypt32.CryptProtectData(
        ctypes.byref(in_blob),
        "GitManagerRemoteSecrets",
        None,
        None,
        None,
        0x01,
        ctypes.byref(out_blob),
    )
    if not ok:
        raise GitError(f"Windows DPAPI 加密失败（错误码 {ctypes.GetLastError()}）。")
    try:
        return ctypes.string_at(out_blob.pbData, out_blob.cbData)
    finally:
        kernel32.LocalFree(out_blob.pbData)


def _dpapi_unprotect(enc_bytes):
    if not _dpapi_supported():
        raise GitError("当前系统不支持 Windows DPAPI 解密。")
    crypt32 = ctypes.windll.crypt32
    kernel32 = ctypes.windll.kernel32
    crypt32.CryptUnprotectData.argtypes = [
        ctypes.POINTER(_DATA_BLOB),
        ctypes.POINTER(wintypes.LPWSTR),
        ctypes.POINTER(_DATA_BLOB),
        ctypes.c_void_p,
        ctypes.c_void_p,
        wintypes.DWORD,
        ctypes.POINTER(_DATA_BLOB),
    ]
    crypt32.CryptUnprotectData.restype = wintypes.BOOL
    kernel32.LocalFree.argtypes = [ctypes.c_void_p]
    kernel32.LocalFree.restype = ctypes.c_void_p

    buf = ctypes.create_string_buffer(enc_bytes, len(enc_bytes))
    in_blob = _DATA_BLOB(len(enc_bytes), ctypes.cast(buf, ctypes.POINTER(ctypes.c_char)))
    out_blob = _DATA_BLOB()
    ok = crypt32.CryptUnprotectData(
        ctypes.byref(in_blob),
        None,
        None,
        None,
        None,
        0x01,
        ctypes.byref(out_blob),
    )
    if not ok:
        raise GitError("无法解密本机令牌文件（可能由其他电脑或其他 Windows 用户加密）。")
    try:
        return ctypes.string_at(out_blob.pbData, out_blob.cbData)
    finally:
        kernel32.LocalFree(out_blob.pbData)


def is_temporary_remote_mode():
    return TEMP_REMOTE_CONFIG is not None


def is_encrypted_remote_storage():
    return REMOTE_SECRETS_PATH.is_file()


def _read_legacy_plaintext_config():
    try:
        if REMOTE_TOKEN_PATH.is_file():
            return parse_remote_token_text(
                REMOTE_TOKEN_PATH.read_text(encoding="utf-8-sig")
            )
    except (OSError, ValueError, TypeError):
        pass
    try:
        if REMOTE_CONFIG_PATH.is_file():
            data = json.loads(REMOTE_CONFIG_PATH.read_text(encoding="utf-8-sig"))
            return normalize_remote_config(data)
    except (OSError, ValueError, TypeError):
        pass
    return None


def has_legacy_plaintext_token_file():
    for candidate in (REMOTE_TOKEN_PATH, REMOTE_CONFIG_PATH):
        if not candidate.is_file():
            continue
        try:
            if candidate == REMOTE_TOKEN_PATH:
                cfg = parse_remote_token_text(candidate.read_text(encoding="utf-8-sig"))
            else:
                cfg = normalize_remote_config(
                    json.loads(candidate.read_text(encoding="utf-8-sig"))
                )
            if any(str((cfg.get(p) or {}).get("token") or "").strip() for p in PLATFORM_SPECS):
                return True
        except (OSError, ValueError, TypeError):
            continue
    return False


def clear_legacy_plaintext_files():
    for candidate in (REMOTE_TOKEN_PATH, REMOTE_CONFIG_PATH):
        if not candidate.is_file():
            continue
        try:
            size = max(candidate.stat().st_size, 0)
            if size:
                candidate.write_bytes(b"\x00" * size)
            candidate.unlink()
        except OSError:
            pass


def _write_encrypted_remote_config(normalized):
    payload = json.dumps(normalized, ensure_ascii=False).encode("utf-8")
    encrypted = _dpapi_protect(payload)
    encoded = base64.b64encode(encrypted)
    REMOTE_SECRETS_PATH.parent.mkdir(parents=True, exist_ok=True)
    temp_path = REMOTE_SECRETS_PATH.with_name(
        f".{REMOTE_SECRETS_PATH.name}.{os.getpid()}.{time.time_ns()}.tmp"
    )
    try:
        temp_path.write_bytes(encoded)
        os.replace(temp_path, REMOTE_SECRETS_PATH)
    except OSError:
        try:
            temp_path.unlink(missing_ok=True)
        except OSError:
            pass
        raise


def _read_encrypted_remote_config():
    encoded = REMOTE_SECRETS_PATH.read_bytes()
    encrypted = base64.b64decode(encoded)
    raw = _dpapi_unprotect(encrypted)
    data = json.loads(raw.decode("utf-8"))
    return normalize_remote_config(data)


def set_temp_remote_config(config):
    global TEMP_REMOTE_CONFIG
    if config is None:
        TEMP_REMOTE_CONFIG = None
        return
    normalized = normalize_remote_config(config)
    _remember_secret_tokens(normalized)
    TEMP_REMOTE_CONFIG = normalized


def load_remote_config():
    if TEMP_REMOTE_CONFIG is not None:
        _remember_secret_tokens(TEMP_REMOTE_CONFIG)
        return normalize_remote_config(TEMP_REMOTE_CONFIG)
    if REMOTE_SECRETS_PATH.is_file():
        try:
            cfg = _read_encrypted_remote_config()
            _remember_secret_tokens(cfg)
            return cfg
        except Exception as exc:
            log_error("读取加密令牌文件失败", exc)
            return normalize_remote_config({})
    legacy = _read_legacy_plaintext_config()
    if legacy is not None:
        _remember_secret_tokens(legacy)
        return legacy
    return normalize_remote_config({})


def save_remote_config(config, temporary=False):
    normalized = normalize_remote_config(config)
    _remember_secret_tokens(normalized)
    if temporary:
        set_temp_remote_config(normalized)
        return
    set_temp_remote_config(None)
    _write_encrypted_remote_config(normalized)
    # 校验可立即解密回读，防止损坏
    _ = _read_encrypted_remote_config()


def migrate_legacy_remote_config():
    legacy = _read_legacy_plaintext_config()
    if legacy is None:
        return False
    if not any(str((legacy.get(p) or {}).get("token") or "").strip() for p in PLATFORM_SPECS):
        clear_legacy_plaintext_files()
        return False
    save_remote_config(legacy, temporary=False)
    check = _read_encrypted_remote_config()
    for platform in PLATFORM_SPECS:
        if (check.get(platform) or {}).get("token") != (legacy.get(platform) or {}).get("token"):
            raise GitError("迁移校验失败，已保留原令牌文件。")
    clear_legacy_plaintext_files()
    return True


def remote_storage_mode_label():
    if is_temporary_remote_mode():
        return "临时内存模式（关闭即清除）"
    if is_encrypted_remote_storage():
        return f"DPAPI 本地加密（{REMOTE_SECRETS_PATH.name}）"
    if has_legacy_plaintext_token_file():
        return f"旧版明文文件（{REMOTE_TOKEN_PATH.name}，建议迁移）"
    return "未配置令牌"


# ==================== 角色权限、密码哈希与审计日志 ====================


def _hash_password(password, salt_hex=None):
    salt = bytes.fromhex(salt_hex) if salt_hex else os.urandom(16)
    digest = hashlib.pbkdf2_hmac(
        "sha256",
        str(password).encode("utf-8"),
        salt,
        200_000,
    )
    return salt.hex(), digest.hex()


def load_security_config():
    data = _read_json_file(SECURITY_CONFIG_PATH, {})
    if not isinstance(data, dict):
        data = {}
    return {
        "enabled": bool(data.get("enabled", False)),
        "password_salt": str(data.get("password_salt") or ""),
        "password_hash": str(data.get("password_hash") or ""),
        "auto_lock_minutes": max(1, min(240, int(data.get("auto_lock_minutes") or 15))),
        "require_password_on_danger": bool(data.get("require_password_on_danger", True)),
        "require_operator_name": bool(data.get("require_operator_name", True)),
    }


def save_security_config(cfg):
    _write_json_atomic(SECURITY_CONFIG_PATH, cfg)


def is_security_enabled():
    cfg = load_security_config()
    return bool(cfg["enabled"] and cfg["password_salt"] and cfg["password_hash"])


def set_admin_password(new_password, auto_lock_minutes=15, require_password_on_danger=True, require_operator_name=True):
    pwd = str(new_password or "")
    if len(pwd) < 6:
        raise GitError("管理员密码至少需要 6 位。")
    salt_hex, hash_hex = _hash_password(pwd)
    cfg = {
        "enabled": True,
        "password_salt": salt_hex,
        "password_hash": hash_hex,
        "auto_lock_minutes": max(1, min(240, int(auto_lock_minutes or 15))),
        "require_password_on_danger": bool(require_password_on_danger),
        "require_operator_name": bool(require_operator_name),
    }
    save_security_config(cfg)
    return cfg


def verify_admin_password(password):
    cfg = load_security_config()
    if not (cfg["enabled"] and cfg["password_salt"] and cfg["password_hash"]):
        return True
    try:
        _salt, candidate = _hash_password(password, cfg["password_salt"])
    except (ValueError, TypeError):
        return False
    return hmac.compare_digest(candidate, cfg["password_hash"])


def current_windows_user():
    try:
        return getpass.getuser()
    except Exception:
        return os.environ.get("USERNAME") or "unknown"


def record_audit(
    action,
    result,
    project="",
    target_repo="",
    detail="",
    operator=None,
    role=None,
):
    entry = {
        "time": datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
        "windows_user": current_windows_user(),
        "operator": str(_SESSION_OPERATOR if operator is None else operator).strip() or current_windows_user(),
        "role": str(_SESSION_ROLE if role is None else role),
        "action": str(action),
        "project": str(project or ""),
        "target_repo": str(target_repo or ""),
        "result": str(result),
        "detail": _scrub_secrets(str(detail or ""))[:600],
    }
    try:
        AUDIT_LOG_PATH.parent.mkdir(parents=True, exist_ok=True)
        with AUDIT_LOG_PATH.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(entry, ensure_ascii=False) + "\n")
    except OSError:
        pass


def load_audit_entries(limit=500):
    if not AUDIT_LOG_PATH.is_file():
        return []
    entries = []
    try:
        lines = AUDIT_LOG_PATH.read_text(encoding="utf-8-sig").splitlines()
    except OSError:
        return []
    for line in reversed(lines):
        line = line.strip()
        if not line:
            continue
        try:
            item = json.loads(line)
            if isinstance(item, dict):
                entries.append(item)
                if len(entries) >= limit:
                    break
        except (ValueError, TypeError):
            continue
    return entries


# ==================== 工程分组与批量登记表 ====================


def _project_id_for_path(path):
    norm = os.path.normcase(str(Path(path).resolve()))
    return hashlib.sha1(norm.encode("utf-8")).hexdigest()[:12]


def normalize_remote_subdir(value):
    text = str(value or "").strip().replace("\\", "/")
    text = re.sub(r"/+", "/", text).strip("/")
    if not text:
        return ""
    if re.match(r"^[A-Za-z]:", text):
        raise GitError("远端目标子目录不能是磁盘绝对路径（例如 C:\\...），请填写相对路径（如 CQ 或 实验1/硬件）。")
    parts = []
    for part in text.split("/"):
        if not part or part == ".":
            continue
        if part == "..":
            raise GitError("远端目标子目录不能包含“..”。")
        if any(ch in part for ch in '<>:"|?*\0'):
            raise GitError("远端目标子目录不能包含特殊字符 <>:\"|?*。")
        parts.append(part)
    return "/".join(parts)


def load_projects_registry():
    data = _read_json_file(PROJECTS_REGISTRY_PATH, None)
    if not isinstance(data, dict):
        data = {"groups": [DEFAULT_PROJECT_GROUP], "projects": []}
        selected = load_selected_project()
        if selected is not None and selected.is_dir():
            data["projects"].append(
                {
                    "id": _project_id_for_path(selected),
                    "name": selected.name,
                    "path": str(selected.resolve()),
                    "group": DEFAULT_PROJECT_GROUP,
                    "remote_repo_name": sanitize_repo_name(selected.name),
                    "remote_subdir": "",
                    "enabled": True,
                    "last_remote_sync_at": "",
                    "last_remote_head": "",
                    "last_backup_result": "",
                    "last_backup_error": "",
                }
            )
            try:
                save_projects_registry(data)
            except OSError:
                pass
    groups = [str(g).strip() for g in (data.get("groups") or []) if str(g).strip()]
    if DEFAULT_PROJECT_GROUP not in groups:
        groups.insert(0, DEFAULT_PROJECT_GROUP)
    projects = []
    seen_ids = set()
    for item in data.get("projects") or []:
        if not isinstance(item, dict) or not item.get("path"):
            continue
        try:
            resolved = Path(item["path"]).resolve()
        except OSError:
            continue
        pid = _project_id_for_path(resolved)
        if pid in seen_ids:
            continue
        seen_ids.add(pid)
        group = str(item.get("group") or DEFAULT_PROJECT_GROUP).strip() or DEFAULT_PROJECT_GROUP
        if group not in groups:
            groups.append(group)
        remote_name = str(item.get("remote_repo_name") or "").strip() or sanitize_repo_name(resolved.name)
        try:
            remote_subdir = normalize_remote_subdir(item.get("remote_subdir") or "")
        except GitError:
            remote_subdir = ""
        projects.append(
            {
                "id": pid,
                "name": resolved.name,
                "path": str(resolved),
                "group": group,
                "remote_repo_name": remote_name,
                "remote_subdir": remote_subdir,
                "enabled": bool(item.get("enabled", True)),
                "last_remote_sync_at": str(item.get("last_remote_sync_at") or ""),
                "last_remote_head": str(item.get("last_remote_head") or ""),
                "last_backup_result": str(item.get("last_backup_result") or ""),
                "last_backup_error": str(item.get("last_backup_error") or ""),
            }
        )
    return {"groups": groups, "projects": projects}


def save_projects_registry(registry):
    _write_json_atomic(PROJECTS_REGISTRY_PATH, registry)


def upsert_registry_project(path, group=None, remote_repo_name=None, remote_subdir=None):
    resolved = Path(path).resolve()
    pid = _project_id_for_path(resolved)
    registry = load_projects_registry()
    existing = next((item for item in registry["projects"] if item["id"] == pid), None)
    if existing is not None:
        existing["name"] = resolved.name
        existing["path"] = str(resolved)
        if group is not None:
            g = str(group).strip() or DEFAULT_PROJECT_GROUP
            existing["group"] = g
            if g not in registry["groups"]:
                registry["groups"].append(g)
        if remote_repo_name is not None:
            rname = str(remote_repo_name).strip()
            if rname:
                existing["remote_repo_name"] = rname
        if remote_subdir is not None:
            existing["remote_subdir"] = normalize_remote_subdir(remote_subdir)
    else:
        g = str(group or DEFAULT_PROJECT_GROUP).strip() or DEFAULT_PROJECT_GROUP
        if g not in registry["groups"]:
            registry["groups"].append(g)
        rname = str(remote_repo_name or "").strip() or sanitize_repo_name(resolved.name)
        rsub = normalize_remote_subdir(remote_subdir) if remote_subdir is not None else ""
        existing = {
            "id": pid,
            "name": resolved.name,
            "path": str(resolved),
            "group": g,
            "remote_repo_name": rname,
            "remote_subdir": rsub,
            "enabled": True,
            "last_remote_sync_at": "",
            "last_remote_head": "",
            "last_backup_result": "",
            "last_backup_error": "",
        }
        registry["projects"].append(existing)
    save_projects_registry(registry)
    return existing


def remove_registry_project(path):
    pid = _project_id_for_path(path)
    registry = load_projects_registry()
    before = len(registry["projects"])
    registry["projects"] = [item for item in registry["projects"] if item["id"] != pid]
    if len(registry["projects"]) != before:
        save_projects_registry(registry)


def update_registry_project_sync(path, head=None, synced_at=None, result=None, error=""):
    pid = _project_id_for_path(path)
    registry = load_projects_registry()
    item = next((p for p in registry["projects"] if p["id"] == pid), None)
    if item is None:
        return
    if head is not None:
        item["last_remote_head"] = str(head)
    if synced_at is not None:
        item["last_remote_sync_at"] = str(synced_at)
    if result is not None:
        item["last_backup_result"] = str(result)
    item["last_backup_error"] = _scrub_secrets(str(error or ""))[:300]
    save_projects_registry(registry)


def resolve_project_remote_repo_name(path):
    if path is None:
        return ""
    pid = _project_id_for_path(path)
    registry = load_projects_registry()
    item = next((p for p in registry["projects"] if p["id"] == pid), None)
    if item is not None and item.get("remote_repo_name"):
        return item["remote_repo_name"]
    return sanitize_repo_name(Path(path).name)


def resolve_project_remote_subdir(path):
    if path is None:
        return ""
    pid = _project_id_for_path(path)
    registry = load_projects_registry()
    item = next((p for p in registry["projects"] if p["id"] == pid), None)
    if item is not None:
        try:
            return normalize_remote_subdir(item.get("remote_subdir") or "")
        except GitError:
            return ""
    return ""


def check_remote_name_conflicts(entries):
    mapping = {}
    for entry in entries:
        rname = str(entry.get("remote_repo_name") or "").strip().lower()
        if not rname:
            continue
        try:
            sub = normalize_remote_subdir(entry.get("remote_subdir") or "").lower()
        except GitError:
            sub = ""
        key = f"{rname}/{sub}" if sub else rname
        mapping.setdefault(key, []).append(entry)
    return {k: v for k, v in mapping.items() if len(v) > 1}


def inspect_project_summary(entry):
    path = Path(entry["path"])
    summary = dict(entry)
    summary["exists"] = path.is_dir()
    summary["is_repo"] = False
    summary["head"] = ""
    summary["last_backup"] = "--"
    summary["dirty_count"] = 0
    summary["sync_state"] = "目录不存在" if not summary["exists"] else "未初始化"
    if not summary["exists"]:
        return summary
    git_exe = find_git_executable()
    if git_exe is None:
        summary["sync_state"] = "缺少 Git"
        return summary
    if not (path / ".git").exists():
        return summary
    summary["is_repo"] = True
    try:
        head_res = subprocess.run(
            [git_exe, "-C", str(path), "rev-parse", "HEAD"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            creationflags=CREATE_NO_WINDOW,
            timeout=15,
        )
        if head_res.returncode == 0:
            summary["head"] = head_res.stdout.strip()
        log_res = subprocess.run(
            [git_exe, "-C", str(path), "log", "-1", "--format=%ci"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            creationflags=CREATE_NO_WINDOW,
            timeout=15,
        )
        if log_res.returncode == 0 and log_res.stdout.strip():
            summary["last_backup"] = log_res.stdout.strip()[:19]
        st_res = subprocess.run(
            [git_exe, "-C", str(path), "status", "--porcelain"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            creationflags=CREATE_NO_WINDOW,
            timeout=15,
        )
        if st_res.returncode == 0:
            dirty_lines = [line for line in st_res.stdout.splitlines() if line.strip()]
            summary["dirty_count"] = len(dirty_lines)
    except Exception:
        summary["sync_state"] = "检测失败"
        return summary

    if not summary["head"]:
        summary["sync_state"] = "未创建版本"
    elif not summary.get("last_remote_head"):
        summary["sync_state"] = "未同步远端"
    elif summary["last_remote_head"] == summary["head"]:
        summary["sync_state"] = "已同步" if summary["dirty_count"] == 0 else "远端已同步（本地有改动）"
    else:
        summary["sync_state"] = "待推送（本地有新版本）"
    return summary


def enabled_remote_platforms():
    config = load_remote_config()
    platforms = []
    for platform, spec in PLATFORM_SPECS.items():
        entry = config.get(platform) or {}
        if entry.get("enabled") and entry.get("token"):
            platforms.append(platform)
    return platforms


def platform_by_label(label):
    for platform, spec in PLATFORM_SPECS.items():
        if spec["label"] == label:
            return platform
    return None


def sanitize_repo_name(name):
    raw = str(name or "").strip()
    has_non_ascii = any(ord(ch) > 127 for ch in raw)
    cleaned = re.sub(r"[^A-Za-z0-9._-]+", "-", raw).strip(".-")
    if has_non_ascii:
        cleaned = cleaned.strip("._-")
        suffix = hashlib.sha1(raw.encode("utf-8")).hexdigest()[:8]
        if not cleaned:
            return f"project-{suffix}"
        base = cleaned[: 100 - len(suffix) - 1].rstrip("._-") or "project"
        return f"{base}-{suffix}"
    if not cleaned:
        suffix = hashlib.sha1(raw.encode("utf-8")).hexdigest()[:8] if raw else "00000000"
        return f"project-{suffix}"
    if len(cleaned) > 100:
        cleaned = cleaned[:100].rstrip(".-") or "project"
    return cleaned


def build_share_repo_name(project_name=None):
    suffix = "-share"
    base = sanitize_repo_name(project_name or ROOT.name)
    trimmed = base[: 100 - len(suffix)].rstrip(".-") or "project"
    return f"{trimmed}{suffix}"


def remote_repo_link_key(platform, scope, owner, name):
    return "|".join(
        (
            str(platform or ""),
            str(scope or "personal"),
            str(owner or ""),
            str(name or ""),
        )
    ).lower()


def load_remote_repo_links():
    path = APP_DIR / "remote_repo_links.json"
    try:
        data = json.loads(path.read_text(encoding="utf-8-sig"))
    except (OSError, ValueError):
        return {}
    return data if isinstance(data, dict) else {}


def remember_remote_repo_link(
    platform,
    target_scope,
    target_owner,
    target_name,
    source_scope,
    source_owner,
    source_name,
):
    links = load_remote_repo_links()
    key = remote_repo_link_key(
        platform, target_scope, target_owner, target_name
    )
    source_key = remote_repo_link_key(
        platform, source_scope, source_owner, source_name
    )
    if key == source_key:
        return
    links[key] = {
        "platform": platform,
        "target_scope": target_scope or "personal",
        "target_owner": target_owner,
        "target_name": target_name,
        "source_scope": source_scope or "personal",
        "source_owner": source_owner,
        "source_name": source_name,
        "updated_at": datetime.now().isoformat(timespec="seconds"),
    }
    path = APP_DIR / "remote_repo_links.json"
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        temp_path = path.with_suffix(".tmp")
        temp_path.write_text(
            json.dumps(links, ensure_ascii=False, indent=2),
            encoding="utf-8",
        )
        os.replace(temp_path, path)
    except OSError as exc:
        log_error("保存远端仓库关联失败", exc)


def resolve_remote_repo_source(repo):
    platform = str(repo.get("platform") or "")
    scope = str(repo.get("scope") or "personal")
    owner = str(repo.get("owner") or "")
    name = str(repo.get("name") or "")
    link = load_remote_repo_links().get(
        remote_repo_link_key(platform, scope, owner, name)
    )
    if isinstance(link, dict):
        source_platform = str(link.get("platform") or platform)
        source_scope = str(link.get("source_scope") or scope)
        source_owner = str(link.get("source_owner") or "")
        source_name = str(link.get("source_name") or "")
        if (
            source_platform == platform
            and source_owner
            and source_name
            and not (
                source_owner.lower() == owner.lower()
                and source_name.lower() == name.lower()
            )
        ):
            return {
                "platform": platform,
                "source_scope": source_scope,
                "source_owner": source_owner,
                "source_name": source_name,
            }
    for suffix in ("-share", "-clone"):
        if name.lower().endswith(suffix) and len(name) > len(suffix):
            return {
                "platform": platform,
                "source_scope": scope,
                "source_owner": owner,
                "source_name": name[: -len(suffix)],
            }
    return None


def remote_repo_cache_path(platform, source_scope, source_owner, source_name):
    key = hashlib.sha256(
        f"{platform}\0{source_scope or 'personal'}\0{source_owner}\0{source_name}".encode(
            "utf-8"
        )
    ).hexdigest()[:20]
    return (
        APP_DIR
        / "repo_cache"
        / f"{sanitize_repo_name(source_name)}-{key}.git"
    )


def _api_error(platform, status, data):
    if isinstance(data, dict):
        message = (
            data.get("message")
            or data.get("errorMessage")
            or data.get("error_description")
            or data.get("errorCode")
        )
        if not message:
            error = data.get("error")
            if isinstance(error, dict):
                for value in error.values():
                    if isinstance(value, list) and value:
                        message = str(value[0])
                        break
                    if isinstance(value, str) and value:
                        message = value
                        break
            elif isinstance(error, str):
                message = error
        if not message:
            messages = data.get("messages")
            if isinstance(messages, list) and messages:
                message = str(messages[0])
        if message:
            return f"{PLATFORM_SPECS[platform]['label']}：{message}（HTTP {status}）"
    if status == 401:
        return f"{PLATFORM_SPECS[platform]['label']}：令牌无效或无权限（HTTP 401）。"
    if status == 403:
        return f"{PLATFORM_SPECS[platform]['label']}：无权限执行该操作（HTTP 403）。"
    return None


def _request_json(url, method="GET", data=None, headers=None, timeout=30):
    request = urllib.request.Request(url, data=data, method=method)
    for key, value in (headers or {}).items():
        request.add_header(key, value)
    try:
        with urllib.request.urlopen(request, timeout=timeout) as response:
            raw = response.read()
            status = response.status
            parsed = json.loads(raw.decode("utf-8")) if raw else None
            return status, parsed
    except urllib.error.HTTPError as exc:
        try:
            raw = exc.read()
            parsed = json.loads(raw.decode("utf-8")) if raw else None
        except Exception:
            parsed = None
        return exc.code, parsed
    except urllib.error.URLError as exc:
        raise GitError(f"网络错误：{_scrub_secrets(str(exc.reason))}")


def _github_request(method, url, token, body=None, timeout=30):
    headers = {
        "Authorization": f"token {token}",
        "Accept": "application/vnd.github+json",
        "User-Agent": "GitManager",
    }
    data = None
    if body is not None:
        headers["Content-Type"] = "application/json"
        data = json.dumps(body).encode("utf-8")
    return _request_json(url, method=method, data=data, headers=headers, timeout=timeout)


def _codeup_request(method, url, token, body=None, timeout=30):
    headers = {
        "x-yunxiao-token": token,
        "Accept": "application/json",
        "User-Agent": "GitManager",
    }
    data = None
    if body is not None:
        headers["Content-Type"] = "application/json"
        data = json.dumps(body).encode("utf-8")
    return _request_json(url, method=method, data=data, headers=headers, timeout=timeout)


def _codeup_resolve_org_id(token, org_id=None):
    explicit = parse_codeup_org_value(org_id)
    if explicit:
        return explicit
    try:
        cfg_org = parse_codeup_org_value((load_remote_config().get("codeup") or {}).get("org_id"))
        if cfg_org:
            return cfg_org
    except Exception:
        pass
    status, data = _codeup_request("GET", PLATFORM_SPECS["codeup"]["user_api"], token)
    if status == 200 and isinstance(data, dict):
        last_org = str(data.get("lastOrganization") or "").strip()
        if last_org:
            return last_org
    status, data = _codeup_request("GET", PLATFORM_SPECS["codeup"]["orgs_api"], token)
    if status == 200 and isinstance(data, list) and data:
        first = data[0] if isinstance(data[0], dict) else {}
        first_id = str(first.get("id") or first.get("organizationId") or "").strip()
        if first_id:
            return first_id
    raise GitError(
        _api_error("codeup", status, data)
        or "未能自动获取阿里云效组织 ID，请在“远端设置...”中手动填写组织 ID。"
    )


def _codeup_git_credentials(token, clone_user=None, clone_password=None):
    entry = (load_remote_config().get("codeup") or {})
    user = str(clone_user if clone_user is not None else entry.get("clone_user") or "").strip()
    secret = str(clone_password if clone_password is not None else entry.get("clone_password") or "").strip()
    if not user:
        user = derive_owner("codeup", token)
    if not secret:
        secret = token
    _KNOWN_SECRET_TOKENS.add(secret)
    return user, secret


def _codeup_repo_http_url(repo_dict, org_id, repo_name):
    raw_url = ""
    if isinstance(repo_dict, dict):
        raw_url = str(
            repo_dict.get("httpUrlToRepo")
            or repo_dict.get("http_url_to_repo")
            or repo_dict.get("webUrl")
            or ""
        ).strip()
    if raw_url:
        parsed = urllib.parse.urlparse(raw_url)
        host = parsed.netloc.split("@")[-1] or PLATFORM_SPECS["codeup"]["host"]
        path = parsed.path.rstrip("/")
        if not path.endswith(".git"):
            path += ".git"
        return f"https://{host}{path}", host
    if _codeup_is_region_base(org_id):
        host = urllib.parse.urlparse(org_id).netloc.split("@")[-1]
        return f"https://{host}/{repo_name}.git", host
    host = PLATFORM_SPECS["codeup"]["host"]
    return f"https://{host}/{org_id}/{repo_name}.git", host


def _codeup_git_auth(token, repo_dict, org_id, repo_name):
    clean_url, host = _codeup_repo_http_url(repo_dict, org_id, repo_name)
    git_user, git_secret = _codeup_git_credentials(token)
    if _git_supports_config_env():
        basic_raw = f"{git_user}:{git_secret}".encode("utf-8")
        basic_b64 = base64.b64encode(basic_raw).decode("ascii")
        extra_env = {
            "GIT_CONFIG_COUNT": "1",
            "GIT_CONFIG_KEY_0": f"http.https://{host}/.extraHeader",
            "GIT_CONFIG_VALUE_0": f"Authorization: Basic {basic_b64}",
        }
        return clean_url, extra_env
    parsed = urllib.parse.urlparse(clean_url)
    quoted_user = urllib.parse.quote(git_user, safe="")
    quoted_secret = urllib.parse.quote(git_secret, safe="")
    return f"https://{quoted_user}:{quoted_secret}@{host}{parsed.path}", {}


def _codeup_find_repo(token, org_id, repo_name):
    target_lower = str(repo_name or "").strip().lower()
    base = _codeup_repos_base_url(org_id)
    page = 1
    while page <= 5:
        url = f"{base}?search={urllib.parse.quote(repo_name)}&page={page}&perPage=100"
        status, data = _codeup_request("GET", url, token)
        if status != 200 or not isinstance(data, list):
            if status != 200 and page == 1:
                raise GitError(
                    _api_error("codeup", status, data)
                    or f"查询阿里云效 Codeup 仓库失败（HTTP {status}）。"
                )
            break
        for item in data:
            if not isinstance(item, dict):
                continue
            r_name = str(item.get("name") or "").strip()
            r_path = str(item.get("path") or "").strip()
            r_full = str(item.get("pathWithNamespace") or item.get("path_with_namespace") or "").strip()
            if (
                r_path.lower() == target_lower
                or r_name.lower() == target_lower
                or r_full.lower() == target_lower
                or r_full.lower().endswith("/" + target_lower)
            ):
                return item
        if len(data) < 100:
            break
        page += 1
    return None


def _codeup_is_private(data):
    if not isinstance(data, dict):
        return True
    vis = str(data.get("visibility") or data.get("visibilityLevel") or "").strip().lower()
    if vis in ("private", "0"):
        return True
    if vis in ("internal", "public", "10", "20"):
        return False
    return True


def ensure_codeup_repo(token, repo_name, private=True, org_id=None):
    resolved_org = _codeup_resolve_org_id(token, org_id)
    found = _codeup_find_repo(token, resolved_org, repo_name)
    if found is not None:
        return resolved_org, found
    url = _codeup_repos_base_url(resolved_org)
    body = {
        "name": repo_name,
        "path": repo_name,
        "description": "GitManager 自动备份",
        "visibility": "private" if private else "internal",
    }
    status, data = _codeup_request("POST", url, token, body=body)
    if status in (200, 201) and isinstance(data, dict):
        return resolved_org, data
    raise GitError(
        _api_error("codeup", status, data)
        or f"创建阿里云效 Codeup 仓库失败（HTTP {status}）。"
    )


def derive_owner(platform, token):
    spec = PLATFORM_SPECS[platform]
    if platform == "gitee":
        status, data = _request_json(spec["user_api"].format(token=urllib.parse.quote(token)))
    elif platform == "codeup":
        status, data = _codeup_request("GET", _codeup_user_url(), token)
        if status == 200 and isinstance(data, dict):
            user_val = data.get("username") or data.get("name") or data.get("id")
            if user_val:
                return str(user_val)
        raise GitError(
            _api_error(platform, status, data)
            or f"无法通过令牌获取 {spec['label']} 用户信息，请检查令牌。"
        )
    else:
        status, data = _github_request("GET", spec["user_api"], token)
    if status != 200 or not isinstance(data, dict) or not data.get("login"):
        raise GitError(
            _api_error(platform, status, data)
            or f"无法通过令牌获取 {spec['label']} 用户信息，请检查令牌。"
        )
    return data["login"]


def _repo_is_private(data):
    return isinstance(data, dict) and bool(data.get("private"))


def _ensure_public_repo_visibility(platform, token, owner, repo_name):
    spec = PLATFORM_SPECS[platform]
    repo_api = spec["repo_api"].format(
        owner=owner,
        repo=repo_name,
        token=urllib.parse.quote(token),
    )
    if platform == "gitee":
        status, data = _request_json(repo_api)
    else:
        status, data = _github_request("GET", repo_api, token)
    if status != 200:
        raise GitError(_api_error(platform, status, data) or f"查询公开仓库失败（HTTP {status}）。")
    if not _repo_is_private(data):
        return
    if platform == "gitee":
        form = urllib.parse.urlencode(
            {"access_token": token, "name": repo_name, "private": "false"}
        ).encode("utf-8")
        status, data = _request_json(
            repo_api,
            method="PATCH",
            data=form,
            headers={"Content-Type": "application/x-www-form-urlencoded"},
        )
    else:
        status, data = _github_request(
            "PATCH", repo_api, token, body={"private": False}
        )
    if status not in (200, 201):
        detail = _api_error(platform, status, data) or f"设置公开仓库失败（HTTP {status}）。"
        raise GitError(
            f"{detail}\n请登录网页把仓库“{repo_name}”设为公开后重试。"
        )
    if platform == "gitee":
        status, data = _request_json(repo_api)
    else:
        status, data = _github_request("GET", repo_api, token)
    if status != 200 or _repo_is_private(data):
        raise GitError(
            f"{spec['label']} 仓库“{repo_name}”仍为私有，无法作为公开分享仓库。\n"
            "请登录网页 → 仓库设置 → 设为公开后重试。"
        )


def ensure_remote_repo(platform, token, repo_name, private=True):
    owner = derive_owner(platform, token)
    spec = PLATFORM_SPECS[platform]

    if platform == "gitee":
        status, data = _request_json(
            spec["repo_api"].format(owner=owner, repo=repo_name, token=urllib.parse.quote(token))
        )
        if status == 200:
            return owner
        if status == 404:
            form = urllib.parse.urlencode(
                {
                    "access_token": token,
                    "name": repo_name,
                    "private": "true" if private else "false",
                    "auto_init": "false",
                    "description": "GitManager 自动备份",
                }
            ).encode("utf-8")
            status, data = _request_json(
                spec["create_api"],
                method="POST",
                data=form,
                headers={"Content-Type": "application/x-www-form-urlencoded"},
            )
            if status in (200, 201):
                return owner
            raise GitError(_api_error(platform, status, data) or f"创建 Gitee 仓库失败（HTTP {status}）。")
        raise GitError(_api_error(platform, status, data) or f"查询 Gitee 仓库失败（HTTP {status}）。")

    status, data = _github_request(
        "GET", spec["repo_api"].format(owner=owner, repo=repo_name), token
    )
    if status == 200:
        return owner
    if status == 404:
        status, data = _github_request(
            "POST",
            spec["create_api"],
            token,
            body={"name": repo_name, "private": private, "auto_init": False},
        )
        if status in (200, 201):
            return owner
        raise GitError(_api_error(platform, status, data) or f"创建 GitHub 仓库失败（HTTP {status}）。")
    raise GitError(_api_error(platform, status, data) or f"查询 GitHub 仓库失败（HTTP {status}）。")


def _remote_git_env(extra=None):
    env = os.environ.copy()
    env["GIT_TERMINAL_PROMPT"] = "0"
    env["GCM_INTERACTIVE"] = "never"
    if extra:
        env.update(extra)
    return env


def _git_supports_config_env():
    """检查 Git 版本是否支持 GIT_CONFIG_COUNT/KEY/VALUE (>= 2.31)，用于避免把令牌放进命令行 URL。"""
    global _GIT_SUPPORTS_CONFIG_ENV
    if _GIT_SUPPORTS_CONFIG_ENV is not None:
        return _GIT_SUPPORTS_CONFIG_ENV
    git_exe = find_git_executable()
    if git_exe is None:
        _GIT_SUPPORTS_CONFIG_ENV = False
        return False
    try:
        res = subprocess.run(
            [git_exe, "--version"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            creationflags=CREATE_NO_WINDOW,
            timeout=10,
        )
        match = re.search(r"(\d+)\.(\d+)", res.stdout or "")
        if match:
            major, minor = int(match.group(1)), int(match.group(2))
            _GIT_SUPPORTS_CONFIG_ENV = (major, minor) >= (2, 31)
        else:
            _GIT_SUPPORTS_CONFIG_ENV = False
    except Exception:
        _GIT_SUPPORTS_CONFIG_ENV = False
    return _GIT_SUPPORTS_CONFIG_ENV


def _remote_git_url(platform, owner, token, repo_name, host=None, username=None):
    spec = PLATFORM_SPECS[platform]
    quoted_user = urllib.parse.quote(username or owner, safe="")
    quoted_token = urllib.parse.quote(token, safe="")
    target_host = host or spec["host"]
    return f"https://{quoted_user}:{quoted_token}@{target_host}/{owner}/{repo_name}.git"


def _remote_git_auth(platform, owner, token, repo_name, host=None, username=None):
    """返回 (url, extra_env)。Git >= 2.31 时通过 HTTP Authorization 头传递令牌，命令行 URL 不含令牌。"""
    spec = PLATFORM_SPECS[platform]
    target_host = host or spec["host"]
    clean_url = f"https://{target_host}/{owner}/{repo_name}.git"
    if not token:
        return clean_url, {}
    _KNOWN_SECRET_TOKENS.add(str(token).strip())
    if _git_supports_config_env():
        basic_user = username or owner
        basic_raw = f"{basic_user}:{token}".encode("utf-8")
        basic_b64 = base64.b64encode(basic_raw).decode("ascii")
        extra_env = {
            "GIT_CONFIG_COUNT": "1",
            "GIT_CONFIG_KEY_0": f"http.https://{target_host}/.extraHeader",
            "GIT_CONFIG_VALUE_0": f"Authorization: Basic {basic_b64}",
        }
        return clean_url, extra_env
    return _remote_git_url(platform, owner, token, repo_name, host=host, username=username), {}


def parse_gitee_enterprise_target(value):
    text = str(value or "").strip()
    if not text:
        return None
    if "://" in text:
        parsed = urllib.parse.urlparse(text)
        host = parsed.netloc
        path = parsed.path.lstrip("/")
    else:
        text = text.strip("/")
        parts = text.split("/", 1)
        if "." in parts[0]:
            host = parts[0]
            path = parts[1] if len(parts) > 1 else ""
        else:
            host = "gitee.com"
            path = text
    path = path.strip("/")
    owner = path.split("/", 1)[0] if path else ""
    if not host or not owner:
        raise GitError(
            "Gitee 企业空间格式不正确，请填写企业空间路径，例如 cuihengrong，"
            "或直接粘贴 e.gitee.com/cuihengrong。"
        )
    if host.lower() in ("e.gitee.com", "www.e.gitee.com"):
        host = "gitee.com"
    return host, owner


def build_backup_targets(config):
    targets = []
    errors = []
    gitee = config.get("gitee") or {}
    gitee_token = str(gitee.get("token") or "").strip()
    if _to_bool(gitee.get("backup_personal"), bool(gitee_token)):
        if gitee_token:
            targets.append(("gitee", "个人", None, None))
        else:
            errors.append("已勾选 Gitee 个人仓库备份，但未填写 Gitee 令牌。")
    enterprise_value = str(gitee.get("enterprise") or "").strip()
    if _to_bool(gitee.get("backup_enterprise"), bool(enterprise_value)):
        if not gitee_token:
            errors.append("已勾选 Gitee 企业空间备份，但未填写 Gitee 令牌。")
        elif not enterprise_value:
            errors.append("已勾选 Gitee 企业空间备份，但未填写企业空间路径。")
        else:
            try:
                host, owner = parse_gitee_enterprise_target(enterprise_value)
                targets.append(
                    (
                        "gitee",
                        f"企业空间 {enterprise_value}",
                        owner,
                        host,
                    )
                )
            except GitError as exc:
                errors.append(str(exc))
    github = config.get("github") or {}
    github_token = str(github.get("token") or "").strip()
    github_owner = parse_github_owner_value(github.get("owner"))
    if _to_bool(github.get("backup"), bool(github_token)):
        if github_token:
            label = f"空间 {github_owner}" if github_owner else ""
            targets.append(("github", label, github_owner or None, None))
        else:
            errors.append("已勾选 GitHub 备份，但未填写 GitHub 令牌。")
    codeup = config.get("codeup") or {}
    codeup_token = str(codeup.get("token") or "").strip()
    codeup_org = parse_codeup_org_value(codeup.get("org_id"))
    if _to_bool(codeup.get("backup"), bool(codeup_token)):
        if codeup_token:
            label = f"组织 {codeup_org}" if codeup_org else ""
            targets.append(("codeup", label, codeup_org or None, None))
        else:
            errors.append("已勾选阿里云效 Codeup 备份，但未填写令牌。")
    return targets, errors


def _scrub_secrets(text, token=None):
    result = str(text or "")
    if not result:
        return ""
    tokens = set(_KNOWN_SECRET_TOKENS)
    if token:
        tokens.add(str(token).strip())
    # 按长度降序替换，避免短 token 截断长 token 的脱敏
    for secret in sorted((t for t in tokens if len(t) >= 4), key=len, reverse=True):
        if secret in result:
            result = result.replace(secret, "***")
        quoted = urllib.parse.quote(secret, safe="")
        if quoted and quoted in result:
            result = result.replace(quoted, "***")
    # 顺便遮蔽可能出现在错误输出中的 Authorization 头与 access_token 参数
    result = re.sub(
        r"(access_token=)[^&\s'\"]+",
        r"\1***",
        result,
        flags=re.IGNORECASE,
    )
    result = re.sub(
        r"(Authorization:\s*(?:Basic|Bearer|token)\s+)[^\s'\"]+",
        r"\1***",
        result,
        flags=re.IGNORECASE,
    )
    return result


def clear_directory(directory):
    for root, dirs, files in os.walk(directory, topdown=True):
        for name in dirs:
            path = Path(root) / name
            try:
                os.chmod(path, stat.S_IWRITE)
            except OSError:
                pass
        for name in files:
            path = Path(root) / name
            try:
                os.chmod(path, stat.S_IWRITE)
            except OSError:
                pass

    last_error = None
    for _attempt in range(10):
        try:
            shutil.rmtree(directory)
            return
        except OSError as exc:
            last_error = exc
            time.sleep(0.5)
    raise GitError(f"无法清空目标目录：{last_error}")


def remove_tree_quiet(directory):
    if not directory.exists():
        return
    if directory.is_file() or directory.is_symlink():
        try:
            os.chmod(directory, stat.S_IWRITE)
        except OSError:
            pass
        try:
            directory.unlink()
        except OSError:
            pass
        return
    for root, dirs, files in os.walk(directory):
        for name in dirs:
            try:
                os.chmod(Path(root) / name, stat.S_IWRITE)
            except OSError:
                pass
        for name in files:
            try:
                os.chmod(Path(root) / name, stat.S_IWRITE)
            except OSError:
                pass
    for _ in range(3):
        try:
            shutil.rmtree(directory)
            return
        except OSError:
            time.sleep(0.3)


SIZE_UNIT_PATTERN = r"(B|[KMGT]i?B)"
SIZE_UNIT_MULTIPLIERS = {
    "b": 1,
    "kb": 1024,
    "kib": 1024,
    "mb": 1024 ** 2,
    "mib": 1024 ** 2,
    "gb": 1024 ** 3,
    "gib": 1024 ** 3,
    "tb": 1024 ** 4,
    "tib": 1024 ** 4,
}


def size_unit_label(unit):
    unit = unit.lower()
    multiples = {"kb": "KB", "kib": "KB", "mb": "MB", "mib": "MB", "gb": "GB", "gib": "GB", "tb": "TB", "tib": "TB"}
    return multiples.get(unit, "B")


def format_size(size):
    if size < 1024:
        return f"{size} B"
    units = ("KB", "MB", "GB", "TB")
    value = float(size)
    unit = "B"
    for unit in units:
        value /= 1024
        if value < 1024:
            break
    return f"{value:.1f} {unit}"


def normalize_git_speed(speed):
    if not speed:
        return None
    match = re.fullmatch(
        rf"\s*(\d+(?:\.\d+)?)\s*{SIZE_UNIT_PATTERN}/s\s*",
        speed,
        re.IGNORECASE,
    )
    if not match:
        return speed
    value = float(match.group(1))
    return f"{value:.0f} {size_unit_label(match.group(2))}/s"


def normalize_git_size(size):
    if not size:
        return None
    match = re.fullmatch(
        rf"\s*(\d+(?:\.\d+)?)\s*{SIZE_UNIT_PATTERN}\s*",
        size,
        re.IGNORECASE,
    )
    if not match:
        return size
    value = float(match.group(1))
    unit = match.group(2).lower()
    if unit != "b":
        value_text = f"{value:.1f}"
    else:
        value_text = f"{value:.0f}"
    return f"{value_text} {size_unit_label(unit)}"


def parse_size_bytes(size):
    if not size:
        return None
    match = re.fullmatch(
        rf"\s*(\d+(?:\.\d+)?)\s*{SIZE_UNIT_PATTERN}\s*",
        size,
        re.IGNORECASE,
    )
    if not match:
        return None
    value = float(match.group(1))
    unit = match.group(2).lower()
    return value * SIZE_UNIT_MULTIPLIERS.get(unit, 1)


def parse_speed_bytes(speed):
    if not speed:
        return None
    match = re.fullmatch(
        rf"\s*(\d+(?:\.\d+)?)\s*{SIZE_UNIT_PATTERN}/s\s*",
        speed,
        re.IGNORECASE,
    )
    if not match:
        return None
    value = float(match.group(1))
    unit = match.group(2).lower()
    result = value * SIZE_UNIT_MULTIPLIERS.get(unit, 1)
    return result if result > 0 else None


def format_speed_bytes(value):
    if value is None or value <= 0:
        return None
    if value >= 1024 ** 2:
        return f"{value / (1024 ** 2):.2f} MB/s"
    if value >= 1024:
        return f"{value / 1024:.2f} KB/s"
    return f"{value:.0f} B/s"


def format_duration(seconds):
    if seconds is None or seconds < 0:
        return None
    seconds = int(round(seconds))
    if seconds < 60:
        return f"{seconds}秒"
    minutes, sec = divmod(seconds, 60)
    if minutes < 60:
        return f"{minutes}分{sec:02d}秒"
    hours, minutes = divmod(minutes, 60)
    return f"{hours}小时{minutes:02d}分"


def scan_download_files(target_dir):
    total_size = 0
    files = []
    if not target_dir.is_dir():
        return 0, []
    try:
        candidates = []
        for path in target_dir.rglob("*"):
            if not path.is_file():
                continue
            try:
                stat_result = path.stat()
            except OSError:
                continue
            if ".git" in path.parts:
                continue
            total_size += stat_result.st_size
            candidates.append((stat_result.st_mtime, stat_result.st_size, path))
        candidates.sort(reverse=True)
        for _mtime, size, path in candidates[:5]:
            files.append(f"{path.name} ({format_size(size)})")
    except OSError:
        pass
    return total_size, files


def parse_git_download_progress(line, repo_name):
    text = line.strip()
    if not text:
        return None

    lower = text.lower()
    # 本地枚举/统计/压缩以及 remote: 行的百分比不是文件传输进度，不能拿来更新进度条
    pre_transfer = (
        "remote:" in lower
        or "enumerating objects" in lower
        or "counting objects" in lower
        or "compressing objects" in lower
    )
    percent_match = None if pre_transfer else re.search(r"(\d{1,3})%", text)
    percent = int(percent_match.group(1)) if percent_match else None
    size_match = re.search(
        rf"(\d+(?:\.\d+)?)\s*{SIZE_UNIT_PATTERN}(?!/s)",
        text,
        re.IGNORECASE,
    )
    speed_match = re.search(
        rf"(\d+(?:\.\d+)?)\s*{SIZE_UNIT_PATTERN}/s",
        text,
        re.IGNORECASE,
    )

    phase = None
    if "cloning into" in lower:
        phase = "正在准备克隆"
    elif "enumerating objects" in lower:
        phase = "正在枚举文件"
    elif "counting objects" in lower:
        phase = "正在统计文件"
    elif "compressing objects" in lower:
        phase = "正在压缩文件"
    elif "writing objects" in lower:
        phase = "正在上传文件"
    elif "receiving objects" in lower:
        phase = "正在下载文件"
    elif "resolving deltas" in lower:
        phase = "正在校验文件"
    elif "checking out" in lower:
        phase = "正在写入文件"
    elif "updating files" in lower:
        phase = "正在检出文件"
    elif "remote:" in lower:
        phase = "远端处理中"

    if phase is None and percent_match is None:
        return None

    count_match = re.search(r"\((\d+)/(\d+)\)", text)
    count = (
        f"{count_match.group(1)} / {count_match.group(2)}"
        if count_match
        else ""
    )

    return {
        "repo": repo_name,
        "phase": phase or "正在下载文件",
        "percent": percent,
        "size": normalize_git_size(size_match.group(0).strip()) if size_match else "",
        "speed": normalize_git_speed(speed_match.group(0).strip()) if speed_match else "",
        "count": count,
        "detail": text,
    }


REMOTE_FILE_SIZE_LIMIT = 100 * 1024 * 1024


def find_large_git_files(limit_bytes=REMOTE_FILE_SIZE_LIMIT):
    """查找待推送历史中超过单文件大小限制的对象，返回 [(路径, 字节数), ...]。"""
    objects = run_git("rev-list", "--objects", "HEAD", check=False)
    if objects.returncode != 0:
        return []
    oid_paths = {}
    oids = []
    for line in objects.stdout.splitlines():
        parts = line.split(" ", 1)
        oid = parts[0]
        path = parts[1] if len(parts) > 1 else ""
        if oid not in oid_paths:
            oids.append(oid)
            oid_paths[oid] = path
        elif path and not oid_paths[oid]:
            oid_paths[oid] = path
    if not oids:
        return []
    checked = run_git(
        "cat-file",
        "--batch-check=%(objecttype) %(objectsize) %(objectname)",
        input_text="\n".join(oids),
        check=False,
    )
    if checked.returncode != 0:
        return []
    oversized = []
    for line in checked.stdout.splitlines():
        parts = line.split()
        if len(parts) != 3:
            continue
        obj_type, size_text, oid = parts
        if obj_type != "blob":
            continue
        try:
            size = int(size_text)
        except ValueError:
            continue
        if size > limit_bytes:
            oversized.append((oid_paths.get(oid) or oid[:12], size))
    oversized.sort(key=lambda item: -item[1])
    return oversized


def oversized_files_message(oversized):
    description = "、".join(
        f"{path}（{format_size(size)}）" for path, size in oversized[:3]
    )
    if len(oversized) > 3:
        description += f" 等 {len(oversized)} 个文件"
    return (
        "无法备份到远端：Gitee/GitHub 单个文件大小限制为 100 MB，"
        f"当前工程历史中存在超限文件：{description}。\n"
        "请把大文件移出工程（或加入 .gitignore），并清除包含该文件的旧版本后再备份。"
    )


def estimate_push_pack_bytes(url, git_executable, auth_env=None):
    """本地模拟打包，估算本次推送将上传的字节数，用于计算准确的剩余时间。"""
    try:
        ls = subprocess.run(
            [git_executable, "-c", "credential.helper=", "ls-remote", url, "refs/heads/main"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=_remote_git_env(auth_env),
            creationflags=CREATE_NO_WINDOW,
            timeout=60,
        )
        revs = ["HEAD"]
        if ls.returncode == 0 and ls.stdout.strip():
            remote_sha = ls.stdout.split()[0].strip()
            if remote_sha:
                exists = subprocess.run(
                    [git_executable, "-C", str(ROOT), "cat-file", "-e", remote_sha],
                    capture_output=True,
                    env=_remote_git_env(),
                    creationflags=CREATE_NO_WINDOW,
                    timeout=30,
                )
                if exists.returncode == 0:
                    revs.append(f"^{remote_sha}")
        pack = subprocess.Popen(
            [git_executable, "-C", str(ROOT), "pack-objects", "--revs", "--stdout", "-q"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            env=_remote_git_env(),
            creationflags=CREATE_NO_WINDOW,
        )
        payload = ("\n".join(revs) + "\n").encode("utf-8")

        def feed():
            try:
                pack.stdin.write(payload)
                pack.stdin.close()
            except OSError:
                pass

        threading.Thread(target=feed, daemon=True).start()
        total = 0
        while True:
            chunk = pack.stdout.read(1024 * 1024)
            if not chunk:
                break
            total += len(chunk)
        if pack.wait(timeout=300) != 0:
            return None
        return total or None
    except (OSError, subprocess.SubprocessError):
        return None


def _upload_eta(progress, total_bytes=None):
    speed = parse_speed_bytes(progress.get("speed") or "")
    size = parse_size_bytes(progress.get("size") or "")
    if not speed or size is None:
        return ""
    if total_bytes:
        remaining = max(total_bytes - size, 0.0)
        if remaining <= 0:
            return "0秒"
        return format_duration(remaining / speed) or ""
    percent = progress.get("percent")
    if not percent:
        return ""
    total_size = size * 100.0 / percent
    remaining = max(total_size - size, 0.0)
    return format_duration(remaining / speed) or ""


def ensure_enterprise_remote_repo(platform, token, repo_name, owner, host):
    if platform != "gitee" or (host or "gitee.com") != "gitee.com":
        return owner
    spec = PLATFORM_SPECS[platform]
    repo_api = spec["repo_api"].format(
        owner=owner,
        repo=repo_name,
        token=urllib.parse.quote(token),
    )
    status, data = _request_json(repo_api)
    if status == 200:
        return owner
    if status != 404:
        raise GitError(
            _api_error(platform, status, data)
            or f"查询 Gitee 企业仓库失败（HTTP {status}）。"
        )
    form = urllib.parse.urlencode(
        {
            "access_token": token,
            "name": repo_name,
            "description": "GitManager 自动备份",
            "private": "0",
            "auto_init": "false",
        }
    ).encode("utf-8")
    status, data = _request_json(
        f"https://gitee.com/api/v5/enterprises/{urllib.parse.quote(owner)}/repos",
        method="POST",
        data=form,
        headers={"Content-Type": "application/x-www-form-urlencoded"},
    )
    if status in (200, 201):
        return owner
    raise GitError(
        _api_error(platform, status, data)
        or f"创建 Gitee 企业仓库失败（HTTP {status}）。"
    )


def ensure_github_target_repo(token, repo_name, target_owner, private=True):
    me = derive_owner("github", token)
    target_owner = parse_github_owner_value(target_owner)
    if not target_owner or target_owner.lower() == me.lower():
        return ensure_remote_repo("github", token, repo_name, private)
    repo_url = PLATFORM_SPECS["github"]["repo_api"].format(
        owner=urllib.parse.quote(target_owner),
        repo=urllib.parse.quote(repo_name),
    )
    status, data = _github_request("GET", repo_url, token)
    if status == 200:
        return target_owner
    if status == 404:
        # 若 target_owner 是当前账号有权建库的 GitHub 组织，尝试自动创建私有仓库
        org_status, org_data = _github_request(
            "POST",
            f"https://api.github.com/orgs/{urllib.parse.quote(target_owner)}/repos",
            token,
            body={"name": repo_name, "private": private, "auto_init": False},
        )
        if org_status in (200, 201):
            return target_owner
        raise GitError(
            f"目标 GitHub 仓库“{target_owner}/{repo_name}”不存在，或当前账号无权在该空间创建仓库。\n"
            "请先让导师/管理员在 GitHub 上创建同名私有仓库，并将你的账号加入协作者后再备份。"
        )
    raise GitError(
        _api_error("github", status, data)
        or f"查询 GitHub 目标仓库失败（HTTP {status}）。"
    )


def _check_remote_push_safety(git_executable, url, auth_env, local_head, repo_label=""):
    """非强制推送前检查远端 main 分支是否包含本地未获取或分叉的提交。"""
    ls = subprocess.run(
        [git_executable, "-c", "credential.helper=", "ls-remote", url, "refs/heads/main"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=_remote_git_env(auth_env),
        creationflags=CREATE_NO_WINDOW,
        timeout=60,
    )
    if ls.returncode != 0:
        # ls-remote 失败时不阻塞，交由后续 push 返回真实错误
        return
    output = (ls.stdout or "").strip()
    if not output:
        return
    remote_sha = output.split()[0].strip()
    if not remote_sha or remote_sha == local_head:
        return

    def _is_ancestor(ancestor, descendant):
        res = subprocess.run(
            [git_executable, "-C", str(ROOT), "merge-base", "--is-ancestor", ancestor, descendant],
            capture_output=True,
            creationflags=CREATE_NO_WINDOW,
            timeout=30,
        )
        return res.returncode == 0

    cat = subprocess.run(
        [git_executable, "-C", str(ROOT), "cat-file", "-e", remote_sha],
        capture_output=True,
        creationflags=CREATE_NO_WINDOW,
        timeout=30,
    )
    target_ref = remote_sha
    if cat.returncode != 0:
        fetch = subprocess.run(
            [git_executable, "-c", "credential.helper=", "fetch", "--no-tags", url, "refs/heads/main"],
            cwd=ROOT,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=_remote_git_env(auth_env),
            creationflags=CREATE_NO_WINDOW,
            timeout=300,
        )
        if fetch.returncode != 0:
            return
        target_ref = "FETCH_HEAD"

    if _is_ancestor(target_ref, local_head):
        return
    if _is_ancestor(local_head, target_ref):
        raise RemoteConflictError(
            f"远端仓库 {repo_label}（{remote_sha[:12]}）包含比本地（{local_head[:12]}）更新的版本。\n"
            "为防止覆盖队友刚上传的成果，已阻止默认推送。请先从远端下载最新版本。"
        )
    raise RemoteConflictError(
        f"远端仓库 {repo_label}（{remote_sha[:12]}）与本地（{local_head[:12]}）历史已分叉"
        "（可能有人刚上传了新提交，或本地曾删除/重写过版本）。\n"
        "为防止团队数据丢失，已阻止默认推送。"
    )


def fetch_repos_for_targets(targets, config):
    """获取当前备份目标空间下的已有仓库名列表（去重排序，供下拉框选择）。"""
    seen = set()
    names = []
    errors = []
    for platform, _label, target_owner, _host in targets:
        token = str((config.get(platform) or {}).get("token") or "").strip()
        if not token:
            continue
        try:
            if platform == "gitee":
                scope = "enterprise" if target_owner else "personal"
                records = list_managed_repos(
                    platform, token, scope=scope, enterprise=target_owner
                )
                for rec in records:
                    name = str(rec.get("name") or "").strip()
                    if name and name.lower() not in seen:
                        seen.add(name.lower())
                        names.append(name)
            elif platform == "codeup":
                records = list_managed_repos(
                    platform, token, scope="enterprise", enterprise=target_owner
                )
                for rec in records:
                    name = str(rec.get("path") or rec.get("name") or "").strip()
                    if name and name.lower() not in seen:
                        seen.add(name.lower())
                        names.append(name)
            else:
                records = list_managed_repos(platform, token, scope="personal")
                me = derive_owner(platform, token)
                match_owner = (target_owner or me).lower()
                # 优先展示目标空间下的仓库（短名），其他协作仓库以 owner/repo 补充
                primary = []
                secondary = []
                for rec in records:
                    r_owner = str(rec.get("owner") or "").strip()
                    r_name = str(rec.get("name") or "").strip()
                    if not r_name:
                        continue
                    if r_owner.lower() == match_owner:
                        primary.append(r_name)
                    elif not target_owner:
                        secondary.append(f"{r_owner}/{r_name}" if r_owner else r_name)
                for item in primary + secondary:
                    if item.lower() not in seen:
                        seen.add(item.lower())
                        names.append(item)
        except Exception as exc:
            errors.append(_scrub_secrets(str(exc), token))
    return sorted(names, key=str.casefold), errors


def _sync_tracked_files_into_subdir(src_repo, dest_subdir, git_executable):
    """把本地仓库已跟踪的文件（自动遵守 .gitignore、排除令牌与运行时文件）同步到 dest_subdir。"""
    excluded = {name.lower() for name in TOOL_EXCLUDED_FILES}
    if dest_subdir.exists():
        clear_directory(dest_subdir)
    dest_subdir.mkdir(parents=True, exist_ok=True)
    ls = subprocess.run(
        [git_executable, "-C", str(src_repo), "ls-files", "-z"],
        capture_output=True,
        creationflags=CREATE_NO_WINDOW,
        timeout=60,
    )
    if ls.returncode != 0:
        raise GitError("读取本地工程文件清单失败，请确认已创建本地备份。")
    copied = 0
    for raw_rel in (ls.stdout or b"").split(b"\x00"):
        if not raw_rel:
            continue
        rel = raw_rel.decode("utf-8", errors="surrogateescape")
        rel_path = Path(rel)
        if any(part.lower() == ".git" for part in rel_path.parts):
            continue
        if rel_path.name.lower() in excluded:
            continue
        src_file = src_repo / rel_path
        if not src_file.is_file():
            continue
        dst_file = dest_subdir / rel_path
        dst_file.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src_file, dst_file)
        copied += 1
    return copied


def push_project_subdir_to_remote(
    platform,
    token,
    subdir,
    private=True,
    progress_callback=None,
    repo_name=None,
    owner=None,
    host=None,
):
    """将当前工程内容安全保存到远端仓库的指定子目录中，不影响该仓库内的其他文件夹和文件。"""
    clean_subdir = normalize_remote_subdir(subdir)
    if not clean_subdir:
        return push_project_to_remote(
            platform,
            token,
            private=private,
            progress_callback=progress_callback,
            repo_name=repo_name,
            owner=owner,
            host=host,
            force_push=False,
        )
    if not is_repo():
        raise GitError("当前工程还不是 Git 仓库，请先点击“创建备份”。")
    head = get_current_head()
    if not head:
        raise GitError("当前工程还没有任何版本，请先点击“创建备份”。")

    repo_name = sanitize_repo_name(repo_name or resolve_project_remote_repo_name(ROOT))
    oversized = find_large_git_files()
    if oversized:
        raise GitError(oversized_files_message(oversized))
    username = None
    if platform == "codeup":
        owner, repo_dict = ensure_codeup_repo(token, repo_name, private=private, org_id=owner)
        url, auth_env = _codeup_git_auth(token, repo_dict, owner, repo_name)
    else:
        if owner:
            owner = owner.strip().strip("/")
            if platform == "github":
                owner = ensure_github_target_repo(token, repo_name, owner, private)
            else:
                owner = ensure_enterprise_remote_repo(platform, token, repo_name, owner, host)
            username = derive_owner(platform, token)
        else:
            owner = ensure_remote_repo(platform, token, repo_name, private)
        url, auth_env = _remote_git_auth(
            platform,
            owner,
            token,
            repo_name,
            host=host,
            username=username,
        )
    git_executable = find_git_executable()
    if git_executable is None:
        raise GitError("找不到 Git。请安装 Git，或将便携版 Git 放到工程目录下的 tools\\git。")

    last_err = ""
    for attempt in range(1, 4):
        if progress_callback is not None:
            progress_callback({
                "repo": f"{repo_name}/{clean_subdir}",
                "phase": f"正在获取远端仓库（第 {attempt} 次）" if attempt > 1 else "正在获取远端仓库内容",
                "percent": 20,
                "size": "",
                "speed": "",
                "count": "",
                "eta": "",
                "files": [],
                "direction": "upload",
            })
        temp_root = Path(tempfile.mkdtemp(prefix=".gitmgr_sub_"))
        work_dir = temp_root / "repo"
        try:
            ls_res = subprocess.run(
                [git_executable, "-c", "credential.helper=", "ls-remote", url, "refs/heads/main"],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                env=_remote_git_env(auth_env),
                creationflags=CREATE_NO_WINDOW,
                timeout=60,
            )
            remote_has_main = ls_res.returncode == 0 and bool((ls_res.stdout or "").strip())
            if remote_has_main:
                clone_res = subprocess.run(
                    [
                        git_executable,
                        "-c",
                        "credential.helper=",
                        "clone",
                        "--depth",
                        "1",
                        "--single-branch",
                        "--branch",
                        "main",
                        url,
                        str(work_dir),
                    ],
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    env=_remote_git_env(auth_env),
                    creationflags=CREATE_NO_WINDOW,
                    timeout=600,
                )
                if clone_res.returncode != 0:
                    detail = _scrub_secrets((clone_res.stderr or clone_res.stdout).strip(), token)
                    raise GitError(f"获取远端仓库“{owner}/{repo_name}”失败：\n{detail}")
            else:
                work_dir.mkdir(parents=True, exist_ok=True)
                subprocess.run(
                    [git_executable, "-C", str(work_dir), "init", "-b", "main"],
                    check=True,
                    capture_output=True,
                    creationflags=CREATE_NO_WINDOW,
                    timeout=30,
                )

            # 同步子目录内容
            dest_sub = work_dir.joinpath(*clean_subdir.split("/"))
            if progress_callback is not None:
                progress_callback({
                    "repo": f"{repo_name}/{clean_subdir}",
                    "phase": f"正在更新子目录 {clean_subdir}",
                    "percent": 55,
                    "size": "",
                    "speed": "",
                    "count": "",
                    "eta": "",
                    "files": [],
                    "direction": "upload",
                })
            _sync_tracked_files_into_subdir(ROOT, dest_sub, git_executable)

            subprocess.run(
                [git_executable, "-C", str(work_dir), "config", "user.name", "GitManager"],
                capture_output=True,
                creationflags=CREATE_NO_WINDOW,
                timeout=30,
            )
            subprocess.run(
                [git_executable, "-C", str(work_dir), "config", "user.email", "gitmanager@local"],
                capture_output=True,
                creationflags=CREATE_NO_WINDOW,
                timeout=30,
            )
            add_res = subprocess.run(
                [git_executable, "-C", str(work_dir), "add", "-A", "--", clean_subdir],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                creationflags=CREATE_NO_WINDOW,
                timeout=120,
            )
            if add_res.returncode != 0:
                raise GitError(f"暂存子目录失败：{add_res.stderr or add_res.stdout}")

            st_res = subprocess.run(
                [git_executable, "-C", str(work_dir), "status", "--porcelain", "--", clean_subdir],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                creationflags=CREATE_NO_WINDOW,
                timeout=60,
            )
            if not (st_res.stdout or "").strip():
                if progress_callback is not None:
                    progress_callback({
                        "repo": f"{repo_name}/{clean_subdir}",
                        "phase": "子目录与远端一致，无需上传",
                        "percent": 100,
                        "size": "",
                        "speed": "",
                        "count": "",
                        "eta": "0秒",
                        "files": [],
                        "direction": "upload",
                    })
                return owner, repo_name, head

            stamp = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
            commit_msg = f"备份子目录 {clean_subdir}（{ROOT.name} {stamp}）"
            c_res = subprocess.run(
                [git_executable, "-C", str(work_dir), "commit", "-m", commit_msg],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                creationflags=CREATE_NO_WINDOW,
                timeout=120,
            )
            if c_res.returncode != 0:
                raise GitError(f"提交子目录变更失败：{c_res.stderr or c_res.stdout}")

            if progress_callback is not None:
                progress_callback({
                    "repo": f"{repo_name}/{clean_subdir}",
                    "phase": f"正在推送子目录 {clean_subdir}",
                    "percent": 85,
                    "size": "",
                    "speed": "",
                    "count": "",
                    "eta": "",
                    "files": [],
                    "direction": "upload",
                })
            p_res = subprocess.run(
                [git_executable, "-c", "credential.helper=", "push", url, "HEAD:refs/heads/main"],
                cwd=work_dir,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                env=_remote_git_env(auth_env),
                creationflags=CREATE_NO_WINDOW,
                timeout=600,
            )
            if p_res.returncode == 0:
                return owner, repo_name, head
            detail = _scrub_secrets((p_res.stderr or p_res.stdout).strip(), token)
            lowered = detail.lower()
            if ("non-fast-forward" in lowered or "fetch first" in lowered or "[rejected]" in lowered) and attempt < 3:
                last_err = detail
                continue
            if "exceeds quota" in lowered or "hook declined" in lowered:
                raise GitError(
                    "远端拒绝了推送：存在超过 100 MB 的大文件。\n\n" + detail
                )
            raise GitError(
                detail or f"推送子目录到 {PLATFORM_SPECS[platform]['label']} 失败（退出码 {p_res.returncode}）。"
            )
        finally:
            remove_tree_quiet(temp_root)
    raise RemoteConflictError(f"连续重试 3 次仍遇到远端并发更新，请稍后重试：\n{last_err}")


def push_project_to_remote(
    platform,
    token,
    private=True,
    progress_callback=None,
    repo_name=None,
    owner=None,
    host=None,
    force_push=False,
):
    if not is_repo():
        raise GitError("当前工程还不是 Git 仓库，请先点击“创建备份”。")
    head = get_current_head()
    if not head:
        raise GitError("当前工程还没有任何版本，请先点击“创建备份”。")

    repo_name = sanitize_repo_name(repo_name or resolve_project_remote_repo_name(ROOT))
    oversized = find_large_git_files()
    if oversized:
        raise GitError(oversized_files_message(oversized))
    username = None
    if platform == "codeup":
        owner, repo_dict = ensure_codeup_repo(token, repo_name, private=private, org_id=owner)
        url, auth_env = _codeup_git_auth(token, repo_dict, owner, repo_name)
    else:
        if owner:
            owner = owner.strip().strip("/")
            if platform == "github":
                owner = ensure_github_target_repo(token, repo_name, owner, private)
            else:
                owner = ensure_enterprise_remote_repo(platform, token, repo_name, owner, host)
            username = derive_owner(platform, token)
        else:
            owner = ensure_remote_repo(platform, token, repo_name, private)
        url, auth_env = _remote_git_auth(
            platform,
            owner,
            token,
            repo_name,
            host=host,
            username=username,
        )
    git_executable = find_git_executable()
    if git_executable is None:
        raise GitError(
            "找不到 Git。请安装 Git，或将便携版 Git 放到工程目录下的 tools\\git。"
        )

    repo_label = f"{owner}/{repo_name}"
    if not force_push:
        if progress_callback is not None:
            progress_callback({
                "repo": repo_name,
                "phase": "正在检查远端是否有新版本",
                "percent": 0,
                "size": "",
                "speed": "",
                "count": "",
                "eta": "",
                "files": [],
                "direction": "upload",
            })
        _check_remote_push_safety(git_executable, url, auth_env, head, repo_label=repo_label)

    if progress_callback is not None:
        progress_callback({
            "repo": repo_name,
            "phase": "正在准备上传",
            "percent": 0,
            "size": "",
            "speed": "",
            "count": "",
            "eta": "",
            "files": [],
            "direction": "upload",
        })
    total_upload_bytes = estimate_push_pack_bytes(url, git_executable, auth_env=auth_env)
    push_cmd = [
        git_executable,
        "-c",
        "credential.helper=",
        "push",
        "--progress",
    ]
    if force_push:
        push_cmd.append("--force")
    push_cmd.extend([url, "HEAD:refs/heads/main"])
    try:
        process = subprocess.Popen(
            push_cmd,
            cwd=ROOT,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=_remote_git_env(auth_env),
            creationflags=CREATE_NO_WINDOW,
        )
    except OSError as exc:
        raise GitError(f"无法启动 Git 上传：{exc}") from exc

    stderr_lines = []
    if process.stderr is not None:
        for line in iter(process.stderr.readline, ""):
            stderr_lines.append(line)
            progress = parse_git_download_progress(line, repo_name)
            if progress is not None:
                progress["direction"] = "upload"
                progress["eta"] = _upload_eta(progress, total_upload_bytes)
                if progress_callback is not None:
                    progress_callback(progress)
    stdout = process.stdout.read() if process.stdout is not None else ""
    returncode = process.wait()
    if returncode != 0:
        detail = _scrub_secrets(("".join(stderr_lines) or stdout).strip(), token)
        lowered = detail.lower()
        if "non-fast-forward" in lowered or "fetch first" in lowered or "[rejected]" in lowered:
            raise RemoteConflictError(
                f"远端仓库 {repo_label} 拒绝了非强制推送（远端存在更新或分叉提交）。\n"
                "请先从远端下载最新版本，或经管理员确认后再强制覆盖。\n\n"
                f"{detail}"
            )
        if "exceeds quota" in lowered or "hook declined" in lowered:
            raise GitError(
                "远端拒绝了推送：仓库中存在超过远端限制（单文件 100 MB）的大文件。\n"
                "请把大文件移出工程（或加入 .gitignore），并清除包含该文件的旧版本后再备份。\n\n"
                f"{detail}"
            )
        raise GitError(
            detail
            or f"推送到 {PLATFORM_SPECS[platform]['label']} 失败（退出码 {returncode}）。"
        )
    if not private:
        _ensure_public_repo_visibility(platform, token, owner, repo_name)
    return owner, repo_name, head


def list_remote_repos(platform, token):
    spec = PLATFORM_SPECS[platform]
    if platform == "codeup":
        records = list_managed_repos(platform, token, scope="enterprise")
        return sorted(
            (rec.get("path") or rec.get("name") for rec in records if rec.get("name") or rec.get("path")),
            key=str.casefold,
        )
    if platform == "gitee":
        status, data = _request_json(
            spec["list_api"].format(token=urllib.parse.quote(token))
        )
    else:
        status, data = _github_request("GET", spec["list_api"], token)
    if status != 200:
        raise GitError(_api_error(platform, status, data) or f"获取 {spec['label']} 仓库列表失败（HTTP {status}）。")
    if not isinstance(data, list):
        return []
    if platform == "github":
        login = derive_owner(platform, token)
        names = []
        for item in data:
            name = item.get("name")
            if not name:
                continue
            owner = (item.get("owner") or {}).get("login") or login
            names.append(name if owner.lower() == login.lower() else f"{owner}/{name}")
        return sorted(set(names), key=str.casefold)
    return sorted((item.get("name") for item in data if item.get("name")), key=str.casefold)


def list_managed_repos(platform, token, scope="personal", enterprise=None):
    spec = PLATFORM_SPECS[platform]
    records = []
    if platform == "codeup":
        org_id = _codeup_resolve_org_id(token, enterprise)
        repos_base = _codeup_repos_base_url(org_id)
        page = 1
        while page <= 10:
            url = (
                f"{repos_base}"
                f"?page={page}&perPage=100&orderBy=last_activity_at&sort=desc"
            )
            status, data = _codeup_request("GET", url, token)
            if status != 200:
                raise GitError(
                    _api_error(platform, status, data)
                    or f"获取阿里云效 Codeup 仓库列表失败（HTTP {status}）。"
                )
            if not isinstance(data, list):
                break
            for item in data:
                if not isinstance(item, dict):
                    continue
                name = str(item.get("name") or item.get("path") or "").strip()
                path_val = str(item.get("path") or name).strip()
                if not name:
                    continue
                raw_size = item.get("size")
                size_bytes = int(raw_size) * 1024 * 1024 if isinstance(raw_size, (int, float)) else None
                records.append(
                    {
                        "platform": platform,
                        "scope": "enterprise",
                        "owner": org_id,
                        "name": name,
                        "path": path_val,
                        "repo_id": item.get("id"),
                        "http_url": item.get("httpUrlToRepo") or item.get("http_url_to_repo") or "",
                        "private": _codeup_is_private(item),
                        "default_branch": item.get("defaultBranch") or item.get("default_branch") or "main",
                        "size_bytes": size_bytes,
                        "updated_at": item.get("lastActivityAt") or item.get("updatedAt") or item.get("updated_at") or "",
                    }
                )
            if len(data) < 100:
                break
            page += 1
        return sorted(records, key=lambda item: item["name"].casefold())

    if platform == "gitee":
        if scope == "enterprise":
            owner = str(enterprise or "").strip().strip("/")
            if not owner:
                raise GitError("未配置 Gitee 企业空间。")
            page = 1
            while page <= 10:
                url = (
                    f"https://gitee.com/api/v5/enterprises/{urllib.parse.quote(owner)}/repos"
                    f"?access_token={urllib.parse.quote(token)}&per_page=100&page={page}"
                )
                status, data = _request_json(url)
                if status != 200:
                    raise GitError(
                        _api_error(platform, status, data)
                        or f"获取企业空间仓库失败（HTTP {status}）。"
                    )
                if not isinstance(data, list):
                    break
                for item in data:
                    name = item.get("name") or item.get("path")
                    if name:
                        records.append(
                            {
                                "platform": platform,
                                "scope": "enterprise",
                                "owner": owner,
                                "name": name,
                                "private": bool(item.get("private")),
                                "default_branch": item.get("default_branch") or "",
                                "size_bytes": None,
                                "updated_at": item.get("updated_at")
                                or item.get("pushed_at")
                                or "",
                            }
                        )
                if len(data) < 100:
                    break
                page += 1
            return sorted(records, key=lambda item: item["name"].casefold())

        login = derive_owner(platform, token)
        page = 1
        while page <= 10:
            url = (
                f"https://gitee.com/api/v5/user/repos?access_token={urllib.parse.quote(token)}"
                f"&per_page=100&type=all&sort=updated&page={page}"
            )
            status, data = _request_json(url)
            if status != 200:
                raise GitError(
                    _api_error(platform, status, data)
                    or f"获取 Gitee 仓库列表失败（HTTP {status}）。"
                )
            if not isinstance(data, list):
                break
            for item in data:
                namespace = item.get("namespace") or {}
                if namespace.get("type") and namespace.get("type") != "personal":
                    continue
                owner = namespace.get("path") or (item.get("owner") or {}).get("login") or login
                if owner != login:
                    continue
                name = item.get("name") or item.get("path")
                if name:
                    records.append(
                        {
                            "platform": platform,
                            "scope": "personal",
                            "owner": owner,
                            "name": name,
                            "private": bool(item.get("private")),
                            "default_branch": item.get("default_branch") or "",
                            "size_bytes": None,
                            "updated_at": item.get("updated_at")
                            or item.get("pushed_at")
                            or "",
                        }
                    )
            if len(data) < 100:
                break
            page += 1
        return sorted(records, key=lambda item: item["name"].casefold())

    login = derive_owner(platform, token)
    page = 1
    while page <= 10:
        url = (
            f"https://api.github.com/user/repos?per_page=100"
            f"&affiliation=owner,collaborator,organization_member&page={page}"
        )
        status, data = _github_request("GET", url, token)
        if status != 200:
            raise GitError(
                _api_error(platform, status, data)
                or f"获取 GitHub 仓库列表失败（HTTP {status}）。"
            )
        if not isinstance(data, list):
            break
        for item in data:
            name = item.get("name")
            owner = (item.get("owner") or {}).get("login") or login
            if not name:
                continue
            size_kb = item.get("size")
            records.append(
                {
                    "platform": platform,
                    "scope": "personal",
                    "owner": owner,
                    "name": name,
                    "private": bool(item.get("private")),
                    "default_branch": item.get("default_branch") or "",
                    "size_bytes": int(size_kb) * 1024
                    if isinstance(size_kb, (int, float))
                    else None,
                    "updated_at": item.get("updated_at")
                    or item.get("pushed_at")
                    or "",
                }
            )
        if len(data) < 100:
            break
        page += 1
    return sorted(records, key=lambda item: item["name"].casefold())


def _gitee_tree_size_bytes(token, owner, repo_name, ref):
    base = (
        f"https://gitee.com/api/v5/repos/{urllib.parse.quote(owner)}/"
        f"{urllib.parse.quote(repo_name)}/git/trees/"
    )
    token_param = f"access_token={urllib.parse.quote(token)}"

    def fetch(sha, recursive=False):
        query = token_param + ("&recursive=1" if recursive else "")
        return _request_json(
            f"{base}{urllib.parse.quote(sha)}?{query}", timeout=60
        )

    status, data = fetch(ref, recursive=True)
    if status != 200 or not isinstance(data, dict):
        return None
    if not data.get("truncated"):
        return sum(
            int(item.get("size") or 0)
            for item in data.get("tree") or []
            if item.get("type") == "blob"
        )
    # 递归结果被截断时逐层遍历子树
    total = 0
    visited = set()
    pending = [ref]
    while pending:
        sha = pending.pop()
        if sha in visited:
            continue
        visited.add(sha)
        status, data = fetch(sha)
        if status != 200 or not isinstance(data, dict):
            return None
        for item in data.get("tree") or []:
            if item.get("type") == "blob":
                total += int(item.get("size") or 0)
            elif item.get("type") == "tree" and item.get("sha"):
                pending.append(item["sha"])
    return total


def gitee_repo_size_bytes(token, owner, repo_name, default_branch=None):
    """Gitee 列表接口不返回仓库大小，通过 Git Trees API 统计当前分支文件总大小。"""
    branches = []
    if default_branch:
        branches.append(default_branch)
    for branch in ("main", "master"):
        if branch not in branches:
            branches.append(branch)
    for branch in branches:
        size_bytes = _gitee_tree_size_bytes(token, owner, repo_name, branch)
        if size_bytes is not None:
            return size_bytes
    return None


def remote_repo_size_bytes(repo, token):
    if repo.get("size_bytes") is not None:
        return repo["size_bytes"]
    platform = repo.get("platform")
    owner = str(repo.get("owner") or "")
    repo_name = str(repo.get("name") or "")
    try:
        if platform == "gitee":
            return gitee_repo_size_bytes(
                token, owner, repo_name, repo.get("default_branch")
            )
        if platform == "github":
            url = (
                f"https://api.github.com/repos/{urllib.parse.quote(owner)}/"
                f"{urllib.parse.quote(repo_name)}"
            )
            status, data = _github_request("GET", url, token)
            if status == 200 and isinstance(data, dict):
                size_kb = data.get("size")
                if isinstance(size_kb, (int, float)):
                    return int(size_kb) * 1024
    except (GitError, OSError):
        return None
    return None


def create_managed_repo(platform, token, scope, enterprise, repo_name, private):
    repo_name = str(repo_name or "").strip()
    if not re.fullmatch(r"[A-Za-z0-9._-]+", repo_name):
        raise GitError("仓库名只能包含字母、数字、点、下划线、短横线。")
    if platform == "gitee":
        if scope == "enterprise":
            owner = str(enterprise or "").strip().strip("/")
            if not owner:
                raise GitError("未配置 Gitee 企业空间。")
            form = urllib.parse.urlencode(
                {
                    "access_token": token,
                    "name": repo_name,
                    "description": "GitManager 仓库",
                    "private": "0" if private else "1",
                    "auto_init": "false",
                }
            ).encode("utf-8")
            url = (
                f"https://gitee.com/api/v5/enterprises/{urllib.parse.quote(owner)}/repos"
            )
        else:
            form = urllib.parse.urlencode(
                {
                    "access_token": token,
                    "name": repo_name,
                    "description": "GitManager 仓库",
                    "private": "true" if private else "false",
                    "public": "0" if private else "1",
                    "auto_init": "false",
                }
            ).encode("utf-8")
            url = PLATFORM_SPECS["gitee"]["create_api"]
        status, data = _request_json(
            url,
            method="POST",
            data=form,
            headers={"Content-Type": "application/x-www-form-urlencoded"},
        )
        if status in (200, 201):
            return
        raise GitError(
            _api_error(platform, status, data)
            or f"创建 Gitee 仓库失败（HTTP {status}）。"
        )
    if platform == "codeup":
        _org_id, _created = ensure_codeup_repo(
            token, repo_name, private=private, org_id=enterprise
        )
        return
    status, data = _github_request(
        "POST",
        PLATFORM_SPECS["github"]["create_api"],
        token,
        body={"name": repo_name, "private": private, "auto_init": False},
    )
    if status in (200, 201):
        return
    raise GitError(
        _api_error(platform, status, data)
        or f"创建 GitHub 仓库失败（HTTP {status}）。"
    )


def set_managed_repo_visibility(platform, token, owner, repo_name, private):
    spec = PLATFORM_SPECS[platform]
    if platform == "codeup":
        org_id = _codeup_resolve_org_id(token, owner)
        repo_dict = _codeup_find_repo(token, org_id, repo_name)
        if repo_dict is None or not repo_dict.get("id"):
            raise GitError(f"未找到阿里云效 Codeup 仓库：{repo_name}")
        repo_id = urllib.parse.quote(str(repo_dict["id"]), safe="")
        url = f"{_codeup_repos_base_url(org_id)}/{repo_id}"
        status, data = _codeup_request(
            "PUT", url, token, body={"visibility": "private" if private else "internal"}
        )
        if status not in (200, 201, 204):
            raise GitError(
                _api_error(platform, status, data)
                or f"修改阿里云效仓库可见性失败（HTTP {status}）。"
            )
        return
    repo_api = spec["repo_api"].format(
        owner=owner,
        repo=repo_name,
        token=urllib.parse.quote(token),
    )
    if platform == "gitee":
        form = urllib.parse.urlencode(
            {
                "access_token": token,
                "name": repo_name,
                "private": "true" if private else "false",
            }
        ).encode("utf-8")
        status, data = _request_json(
            repo_api,
            method="PATCH",
            data=form,
            headers={"Content-Type": "application/x-www-form-urlencoded"},
        )
    else:
        status, data = _github_request(
            "PATCH", repo_api, token, body={"private": private}
        )
    if status not in (200, 201):
        raise GitError(
            _api_error(platform, status, data)
            or f"修改仓库可见性失败（HTTP {status}）。"
        )


def delete_managed_repo(platform, token, owner, repo_name):
    spec = PLATFORM_SPECS[platform]
    if platform == "codeup":
        org_id = _codeup_resolve_org_id(token, owner)
        repo_dict = _codeup_find_repo(token, org_id, repo_name)
        if repo_dict is None or not repo_dict.get("id"):
            raise GitError(f"未找到阿里云效 Codeup 仓库：{repo_name}")
        repo_id = urllib.parse.quote(str(repo_dict["id"]), safe="")
        url = f"{_codeup_repos_base_url(org_id)}/{repo_id}"
        status, data = _codeup_request("DELETE", url, token)
        if status not in (200, 202, 204):
            raise GitError(
                _api_error(platform, status, data)
                or f"删除阿里云效仓库失败（HTTP {status}）。"
            )
        return
    repo_api = spec["repo_api"].format(
        owner=owner,
        repo=repo_name,
        token=urllib.parse.quote(token),
    )
    if platform == "gitee":
        status, data = _request_json(repo_api, method="DELETE")
    else:
        status, data = _github_request("DELETE", repo_api, token)
    if status not in (200, 202, 204):
        raise GitError(
            _api_error(platform, status, data)
            or f"删除仓库失败（HTTP {status}）。"
        )


def launch_clone_worker(task):
    jobs_dir = APP_DIR / "clone_jobs"
    jobs_dir.mkdir(parents=True, exist_ok=True)
    job_id = f"{time.time_ns()}-{os.getpid()}"
    task_path = jobs_dir / f"{job_id}.task.json"
    result_path = jobs_dir / f"{job_id}.result.json"
    task_path.write_text(
        json.dumps(task, ensure_ascii=False, indent=2),
        encoding="utf-8",
    )
    use_stdin_config = is_temporary_remote_mode()
    if getattr(sys, "frozen", False):
        command = [sys.executable, "--clone-worker", str(task_path), str(result_path)]
    else:
        command = [
            sys.executable,
            str(Path(__file__).resolve()),
            "--clone-worker",
            str(task_path),
            str(result_path),
        ]
    if use_stdin_config:
        command.append("--stdin-config")
    kwargs = {
        "stdin": subprocess.PIPE if use_stdin_config else subprocess.DEVNULL,
        "stdout": subprocess.DEVNULL,
        "stderr": subprocess.DEVNULL,
        "close_fds": True,
    }
    if os.name == "nt":
        kwargs["creationflags"] = CREATE_NO_WINDOW | CREATE_NEW_PROCESS_GROUP
    else:
        kwargs["start_new_session"] = True
    process = subprocess.Popen(command, **kwargs)
    if use_stdin_config and process.stdin is not None:
        try:
            payload = (json.dumps(TEMP_REMOTE_CONFIG, ensure_ascii=False) + "\n").encode("utf-8")
            process.stdin.write(payload)
            process.stdin.flush()
        finally:
            try:
                process.stdin.close()
            except OSError:
                pass
    return process, task_path, result_path


def run_clone_worker(task_path, result_path, use_stdin_config=False):
    if use_stdin_config:
        try:
            raw_line = sys.stdin.buffer.readline()
            if raw_line:
                set_temp_remote_config(json.loads(raw_line.decode("utf-8")))
        except Exception as exc:
            log_error("读取临时令牌配置失败", exc)
    task_file = Path(task_path)
    result_file = Path(result_path)
    task = {}
    try:
        task = json.loads(task_file.read_text(encoding="utf-8"))
        platform = task["platform"]
        action = task.get("action") or "clone"
        action_label = {
            "share": "分享仓库",
            "update": "更新仓库",
        }.get(action, "克隆仓库")
        config = load_remote_config()
        token = str((config.get(platform) or {}).get("token") or "").strip()
        if not token:
            raise GitError("未找到对应平台的远端令牌，请先在“远端设置...”中配置。")
        url = clone_remote_repo_copy(
            platform,
            token,
            task["source_owner"],
            task["source_name"],
            task.get("source_scope") or "personal",
            task.get("target_scope") or "personal",
            task.get("target_enterprise"),
            task["target_name"],
            True if action == "share" else bool(task.get("make_public")),
            overwrite_existing=action in ("share", "update"),
        )
        parsed_url = urllib.parse.urlparse(url)
        url_parts = [part for part in parsed_url.path.split("/") if part]
        target_owner = url_parts[-2] if len(url_parts) >= 2 else ""
        remember_remote_repo_link(
            platform,
            task.get("target_scope") or "personal",
            target_owner,
            task["target_name"],
            task.get("source_scope") or "personal",
            task["source_owner"],
            task["source_name"],
        )
        result = {
            "success": True,
            "action": action,
            "url": url,
            "source_name": task.get("source_name", ""),
            "target_name": task.get("target_name", ""),
            "platform": task.get("platform"),
            "target_scope": task.get("target_scope") or "personal",
            "target_owner": target_owner,
        }
        log_event(
            f"后台{action_label}完成：{task.get('source_name')} -> {task.get('target_name')}，{url}"
        )
    except Exception as exc:
        failed_action = task.get("action") or "clone"
        action_label = {
            "share": "分享仓库",
            "update": "更新仓库",
        }.get(failed_action, "克隆仓库")
        log_error(f"后台{action_label}失败", exc)
        result = {
            "success": False,
            "action": failed_action,
            "error": str(exc),
            "source_name": task.get("source_name", ""),
            "target_name": task.get("target_name", ""),
            "platform": task.get("platform"),
            "target_scope": task.get("target_scope") or "personal",
            "target_owner": "",
        }
    try:
        temp_result = result_file.with_suffix(".tmp")
        temp_result.write_text(
            json.dumps(result, ensure_ascii=False, indent=2),
            encoding="utf-8",
        )
        os.replace(temp_result, result_file)
    except OSError:
        pass
    try:
        task_file.unlink()
    except OSError:
        pass


def clone_remote_repo_copy(
    platform,
    token,
    source_owner,
    source_name,
    source_scope,
    target_scope,
    target_enterprise,
    target_name,
    make_public,
    overwrite_existing=False,
):
    spec = PLATFORM_SPECS[platform]
    target_name = str(target_name or "").strip()
    if not re.fullmatch(r"[A-Za-z0-9._-]+", target_name):
        raise GitError("新仓库名只能包含字母、数字、点、下划线、短横线。")
    auth_user = derive_owner(platform, token)
    if platform == "codeup":
        src_org = _codeup_resolve_org_id(token, source_owner)
        src_repo = _codeup_find_repo(token, src_org, source_name)
        source_url, source_auth_env = _codeup_git_auth(token, src_repo, src_org, source_name)
    else:
        source_url, source_auth_env = _remote_git_auth(
            platform,
            source_owner,
            token,
            source_name,
            host=None,
            username=auth_user,
        )
    git_executable = find_git_executable()
    if git_executable is None:
        raise GitError(
            "找不到 Git。请安装 Git，或将便携版 Git 放到工程目录下的 tools\\git。"
        )
    mirror_dir = remote_repo_cache_path(
        platform, source_scope, source_owner, source_name
    )
    mirror_dir.parent.mkdir(parents=True, exist_ok=True)
    temp_clone_root = None
    cache_reused = (mirror_dir / "HEAD").is_file()
    try:
        if cache_reused:
            fetch_result = subprocess.run(
                [
                    git_executable,
                    "-c",
                    "credential.helper=",
                    "-c",
                    "safe.bareRepository=all",
                    "-C",
                    str(mirror_dir),
                    "fetch",
                    "--prune",
                    "--force",
                    source_url,
                    "+refs/*:refs/*",
                ],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                env=_remote_git_env(source_auth_env),
                creationflags=CREATE_NO_WINDOW,
                timeout=3600,
            )
            if fetch_result.returncode != 0:
                detail = _scrub_secrets(
                    (fetch_result.stderr or fetch_result.stdout).strip(), token
                )
                raise GitError(
                    f"增量更新源仓库失败：\n{detail or f'退出码 {fetch_result.returncode}'}"
                )
        else:
            temp_clone_root = Path(
                tempfile.mkdtemp(prefix=".seed-", dir=str(mirror_dir.parent))
            )
            seed_dir = temp_clone_root / "mirror.git"
            clone_result = subprocess.run(
                [
                    git_executable,
                    "-c",
                    "credential.helper=",
                    "clone",
                    "--mirror",
                    source_url,
                    str(seed_dir),
                ],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                env=_remote_git_env(source_auth_env),
                creationflags=CREATE_NO_WINDOW,
                timeout=3600,
            )
            if clone_result.returncode != 0:
                detail = _scrub_secrets(
                    (clone_result.stderr or clone_result.stdout).strip(), token
                )
                raise GitError(
                    f"克隆源仓库失败：\n{detail or f'退出码 {clone_result.returncode}'}"
                )
            scrub_result = subprocess.run(
                [
                    git_executable,
                    "-c",
                    "credential.helper=",
                    "-c",
                    "safe.bareRepository=all",
                    "-C",
                    str(seed_dir),
                    "remote",
                    "remove",
                    "origin",
                ],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                env=_remote_git_env(),
                creationflags=CREATE_NO_WINDOW,
                timeout=60,
            )
            if scrub_result.returncode != 0:
                detail = _scrub_secrets(
                    (scrub_result.stderr or scrub_result.stdout).strip(), token
                )
                raise GitError(
                    f"清理本地仓库缓存源地址失败：\n{detail or f'退出码 {scrub_result.returncode}'}"
                )
            if mirror_dir.exists():
                remove_tree_quiet(mirror_dir)
            os.replace(seed_dir, mirror_dir)
            remove_tree_quiet(temp_clone_root)
            temp_clone_root = None

        if platform == "codeup":
            target_owner = _codeup_resolve_org_id(token, target_enterprise or source_owner)
            target_host = PLATFORM_SPECS["codeup"]["host"]
            create_scope = "enterprise"
            create_enterprise = target_owner
        elif target_scope == "enterprise":
            if platform != "gitee" or not target_enterprise:
                raise GitError("目标企业空间未配置。")
            target_owner = target_enterprise
            target_host = "gitee.com"
            create_scope = "enterprise"
            create_enterprise = target_owner
        else:
            target_owner = auth_user
            target_host = None
            create_scope = "personal"
            create_enterprise = None

        already_public = False
        if overwrite_existing:
            exists, already_public = get_remote_repo_public_state(
                platform, token, target_owner, target_name
            )
            if not exists:
                create_managed_repo(
                    platform,
                    token,
                    create_scope,
                    create_enterprise,
                    target_name,
                    private=True,
                )
        else:
            create_managed_repo(
                platform,
                token,
                create_scope,
                create_enterprise,
                target_name,
                private=True,
            )

        if platform == "codeup":
            tgt_repo = _codeup_find_repo(token, target_owner, target_name)
            target_url, target_auth_env = _codeup_git_auth(token, tgt_repo, target_owner, target_name)
        else:
            target_url, target_auth_env = _remote_git_auth(
                platform,
                target_owner,
                token,
                target_name,
                host=target_host,
                username=auth_user,
            )
        push_result = subprocess.run(
            [
                git_executable,
                "-c",
                "credential.helper=",
                "-c",
                "safe.bareRepository=all",
                "-C",
                str(mirror_dir),
                "push",
                "--mirror",
                "--force",
                target_url,
            ],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=_remote_git_env(target_auth_env),
            creationflags=CREATE_NO_WINDOW,
            timeout=3600,
        )
        if push_result.returncode != 0:
            detail = _scrub_secrets(
                (push_result.stderr or push_result.stdout).strip(), token
            )
            raise GitError(
                f"推送目标仓库失败：\n{detail or f'退出码 {push_result.returncode}'}"
            )

        if make_public and not already_public:
            set_managed_repo_visibility(
                platform, token, target_owner, target_name, False
            )
        host_for_url = target_host or spec["host"]
        log_event(
            f"复制远端仓库完成：平台={platform}，源={source_owner}/{source_name}，"
            f"目标={target_owner}/{target_name}，"
            f"方式={'增量更新' if cache_reused else '首次同步'}"
        )
        return f"https://{host_for_url}/{target_owner}/{target_name}"
    finally:
        if temp_clone_root is not None:
            remove_tree_quiet(temp_clone_root)


def format_repo_time(value):
    text = str(value or "").strip()
    if not text:
        return "--"
    text = text.replace("T", " ")
    return text[:19] if len(text) >= 19 else text


def get_remote_repo_public_state(platform, token, owner, repo_name):
    spec = PLATFORM_SPECS[platform]
    if platform == "codeup":
        try:
            org_id = _codeup_resolve_org_id(token, owner)
            found = _codeup_find_repo(token, org_id, repo_name)
            if found is not None:
                return True, not _codeup_is_private(found)
        except GitError:
            pass
        return False, False
    repo_api = spec["repo_api"].format(
        owner=owner,
        repo=repo_name,
        token=urllib.parse.quote(token),
    )
    if platform == "gitee":
        status, data = _request_json(repo_api)
    else:
        status, data = _github_request("GET", repo_api, token)
    if status == 200 and isinstance(data, dict):
        return True, not _repo_is_private(data)
    return False, False


def cleanup_stale_git_locks(git_dir):
    """清理上次被强制停止后遗留的锁文件和临时包。"""
    for pattern in ("*.lock", "objects/pack/tmp_pack_*"):
        for path in git_dir.glob(pattern):
            try:
                if path.is_file():
                    path.unlink()
            except OSError:
                pass


def terminate_active_download(active):
    procs = active if isinstance(active, (list, tuple)) else [active]
    for proc in list(procs):
        try:
            terminate_process_tree(proc)
        except Exception:
            pass


def terminate_process_tree(process, timeout=5):
    """结束 git 及其子进程（如 git-remote-https），否则子进程会继续占用管道和文件锁。"""
    if os.name == "nt":
        try:
            subprocess.run(
                ["taskkill", "/F", "/T", "/PID", str(process.pid)],
                capture_output=True,
                creationflags=CREATE_NO_WINDOW,
                timeout=timeout,
            )
        except (OSError, subprocess.SubprocessError):
            pass
    try:
        process.terminate()
    except (OSError, ProcessLookupError):
        pass
    try:
        process.wait(timeout=1.0)
    except (OSError, subprocess.SubprocessError):
        try:
            process.kill()
        except (OSError, ProcessLookupError):
            pass


PARALLEL_DOWNLOAD_WORKERS = 6
PARALLEL_DOWNLOAD_BATCH = 100


def _run_git_capture(
    git_executable,
    cwd,
    args,
    timeout=None,
    track=None,
    track_lock=None,
    auth_env=None,
):
    command = [
        git_executable,
        "-c",
        "credential.helper=",
        "-c",
        "gc.auto=0",
        "-C",
        str(cwd),
        *args,
    ]
    try:
        process = subprocess.Popen(
            command,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=_remote_git_env(auth_env),
            creationflags=CREATE_NO_WINDOW,
        )
    except OSError as exc:
        raise GitError(f"无法启动 Git 下载：{exc}") from exc
    if track is not None and track_lock is not None:
        with track_lock:
            track.append(process)
    try:
        stdout, stderr = process.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        terminate_process_tree(process)
        raise GitError("Git 下载命令超时。")
    finally:
        if track is not None and track_lock is not None:
            with track_lock:
                if process in track:
                    track.remove(process)
    return process.returncode, stdout or "", stderr or ""


def _count_worktree_files(directory):
    count = 0
    total_size = 0
    for root, dirs, files in os.walk(directory):
        if ".git" in dirs:
            dirs.remove(".git")
        for name in files:
            count += 1
            try:
                total_size += (Path(root) / name).stat().st_size
            except OSError:
                pass
    return count, total_size


def _collect_pack_bytes(*directories):
    total = 0
    for directory in directories:
        pack_dir = Path(directory) / ".git" / "objects" / "pack"
        if not pack_dir.is_dir():
            continue
        try:
            for item in pack_dir.iterdir():
                if not item.is_file():
                    continue
                try:
                    total += item.stat().st_size
                except OSError:
                    continue
        except OSError:
            continue
    return total


def _parallel_clone(
    platform,
    token,
    repo_name,
    target_dir,
    git_executable,
    url,
    progress_callback=None,
    cancel_event=None,
    auth_env=None,
):
    """多连接并行下载文件对象；返回 None 表示服务端不支持 --filter，需要回退标准 clone。"""
    global ACTIVE_DOWNLOAD
    try:
        target_dir.mkdir(parents=True, exist_ok=True)
        workers_root = Path(
            tempfile.mkdtemp(prefix=".gitmgr_dl_", dir=str(target_dir.parent))
        )
    except OSError as exc:
        raise GitError(f"无法创建下载临时目录：{exc}") from exc
    procs = []
    procs_lock = threading.Lock()
    done_blobs = 0
    completed_bytes = 0
    done_lock = threading.Lock()
    errors = []
    finished = threading.Event()
    ACTIVE_DOWNLOAD = procs

    def is_cancelled():
        return cancel_event is not None and cancel_event.is_set()

    def report(phase, percent=0, speed="", count="", downloaded_size="", eta="", repo=repo_name):
        if progress_callback is None:
            return
        progress_callback({
            "repo": repo,
            "phase": phase,
            "percent": percent,
            "size": "",
            "speed": speed,
            "count": count,
            "downloaded_size": downloaded_size,
            "eta": eta,
            "files": [],
        })

    try:
        _run_git_capture(git_executable, target_dir, ["init", "-q", "-b", "main"])
        _run_git_capture(git_executable, target_dir, ["remote", "add", "origin", url])
        report("正在获取文件清单", percent=0)
        rc, _out, err = _run_git_capture(
            git_executable,
            target_dir,
            ["fetch", "--depth", "1", "--filter=blob:none", "origin", "main"],
            timeout=300,
            track=procs,
            track_lock=procs_lock,
            auth_env=auth_env,
        )
        if is_cancelled():
            raise DownloadStoppedError("下载已停止。可点击“重新下载”在原目录重新下载。")
        if rc != 0:
            lowered = err.lower()
            if "filter" in lowered or "not recognized" in lowered:
                return None
            detail = _scrub_secrets(err.strip(), token)
            raise GitError(detail or "获取远端文件清单失败。")
        rc, out, err = _run_git_capture(
            git_executable, target_dir, ["ls-tree", "-r", "FETCH_HEAD"]
        )
        if rc != 0:
            return None
        blob_shas = []
        for line in out.splitlines():
            if "\t" not in line:
                continue
            meta = line.split("\t", 1)[0].split()
            if len(meta) >= 3 and meta[1] == "blob":
                blob_shas.append(meta[2])
        total_blobs = len(blob_shas)
        worker_dirs = []
        if total_blobs:
            worker_count = 1 if total_blobs < 30 else min(
                PARALLEL_DOWNLOAD_WORKERS,
                max(2, (total_blobs + 199) // 200),
            )
            groups = [blob_shas[index::worker_count] for index in range(worker_count)]
            for index in range(worker_count):
                worker_dir = workers_root / f"w{index}"
                worker_dir.mkdir(parents=True, exist_ok=True)
                worker_dirs.append(worker_dir)
            report("正在并行下载文件", percent=0, count=f"0 / {total_blobs}", downloaded_size="0 B")

            def worker_fetch(index, shas):
                nonlocal done_blobs, completed_bytes
                worker_dir = worker_dirs[index]
                try:
                    if is_cancelled():
                        return
                    rc, _out, err = _run_git_capture(
                        git_executable,
                        worker_dir,
                        ["init", "-q", "-b", "main"],
                        track=procs,
                        track_lock=procs_lock,
                    )
                    if rc != 0:
                        errors.append(_scrub_secrets(err.strip(), token))
                        return
                    rc, _out, err = _run_git_capture(
                        git_executable,
                        worker_dir,
                        ["fetch", "--depth", "1", "--filter=blob:none", url, "main"],
                        timeout=300,
                        track=procs,
                        track_lock=procs_lock,
                        auth_env=auth_env,
                    )
                    if rc != 0:
                        if not is_cancelled():
                            errors.append(_scrub_secrets(err.strip(), token))
                        return
                    for start in range(0, len(shas), PARALLEL_DOWNLOAD_BATCH):
                        if is_cancelled():
                            return
                        batch = shas[start:start + PARALLEL_DOWNLOAD_BATCH]
                        before_bytes = _collect_pack_bytes(worker_dir)
                        rc, _out, err = _run_git_capture(
                            git_executable,
                            worker_dir,
                            [
                                "fetch",
                                "--no-tags",
                                "--no-write-fetch-head",
                                "--depth",
                                "1",
                                url,
                                *batch,
                            ],
                            timeout=1800,
                            track=procs,
                            track_lock=procs_lock,
                            auth_env=auth_env,
                        )
                        if is_cancelled():
                            return
                        if rc != 0:
                            errors.append(_scrub_secrets(err.strip(), token))
                            return
                        after_bytes = _collect_pack_bytes(worker_dir)
                        with done_lock:
                            done_blobs += len(batch)
                            completed_bytes += max(after_bytes - before_bytes, 0)
                except GitError as exc:
                    if not is_cancelled():
                        errors.append(str(exc))

            def monitor():
                last_bytes = 0
                last_time = time.time()
                smooth_speed = 0.0
                while not finished.wait(0.5):
                    with done_lock:
                        done = done_blobs
                        done_bytes = completed_bytes
                    downloaded = _collect_pack_bytes(target_dir, *worker_dirs)
                    now = time.time()
                    delta_time = max(now - last_time, 0.001)
                    delta_bytes = max(downloaded - last_bytes, 0)
                    current_speed = delta_bytes / delta_time
                    if smooth_speed <= 0:
                        smooth_speed = current_speed
                    else:
                        smooth_speed = smooth_speed * 0.7 + current_speed * 0.3
                    last_bytes = downloaded
                    last_time = now
                    eta_text = ""
                    if done > 0 and done_bytes > 0 and smooth_speed > 0:
                        bytes_per_blob = done_bytes / done
                        remaining_bytes = max(total_blobs - done, 0) * bytes_per_blob
                        eta_text = format_duration(remaining_bytes / smooth_speed) or ""
                    report(
                        "正在并行下载文件",
                        percent=int(90 * done / total_blobs),
                        speed=format_speed_bytes(smooth_speed) or "",
                        count=f"{done} / {total_blobs}",
                        downloaded_size=format_size(downloaded),
                        eta=eta_text,
                    )

            threading.Thread(target=monitor, daemon=True).start()
            threads = []
            try:
                for index, shas in enumerate(groups):
                    thread = threading.Thread(target=worker_fetch, args=(index, shas), daemon=True)
                    thread.start()
                    threads.append(thread)
                for thread in threads:
                    thread.join()
            finally:
                finished.set()
        if is_cancelled():
            raise DownloadStoppedError("下载已停止。可点击“重新下载”在原目录重新下载。")
        if errors:
            log_event(f"并行下载失败：平台={platform}，仓库={repo_name}，目标={target_dir}")
            raise GitError(errors[0] or "并行下载失败。")

        dest_pack = target_dir / ".git" / "objects" / "pack"
        dest_pack.mkdir(parents=True, exist_ok=True)
        for worker_dir in worker_dirs:
            src_pack = worker_dir / ".git" / "objects" / "pack"
            if not src_pack.is_dir():
                continue
            for item in src_pack.iterdir():
                if item.suffix not in (".pack", ".idx"):
                    continue
                dest = dest_pack / item.name
                if dest.exists():
                    continue
                shutil.copyfile(item, dest)

        checkout_finished = threading.Event()

        def checkout_monitor():
            last_files = 0
            last_time = time.time()
            smooth_rate = 0.0
            while not checkout_finished.wait(0.5):
                written, written_bytes = _count_worktree_files(target_dir)
                now = time.time()
                delta_time = max(now - last_time, 0.001)
                current_rate = max(written - last_files, 0) / delta_time
                if smooth_rate <= 0:
                    smooth_rate = current_rate
                else:
                    smooth_rate = smooth_rate * 0.7 + current_rate * 0.3
                last_files = written
                last_time = now
                if total_blobs:
                    percent = min(99, 90 + int(10 * written / total_blobs))
                    count_text = f"{written} / {total_blobs}"
                else:
                    percent = 99
                    count_text = f"{written} 个文件"
                eta_text = ""
                if total_blobs and smooth_rate > 0:
                    remaining_files = max(total_blobs - written, 0)
                    eta_text = format_duration(remaining_files / smooth_rate) or ""
                report(
                    "正在写入工作区文件",
                    percent=percent,
                    count=count_text,
                    downloaded_size=format_size(written_bytes),
                    eta=eta_text,
                )

        report("正在写入工作区文件", percent=90, count=f"0 / {total_blobs}")
        threading.Thread(target=checkout_monitor, daemon=True).start()
        try:
            rc, _out, err = _run_git_capture(
                git_executable,
                target_dir,
                ["checkout", "-B", "main", "FETCH_HEAD"],
                timeout=1800,
                track=procs,
                track_lock=procs_lock,
            )
        finally:
            checkout_finished.set()
        if is_cancelled():
            raise DownloadStoppedError("下载已停止。可点击“重新下载”在原目录重新下载。")
        if rc != 0:
            detail = _scrub_secrets(err.strip(), token)
            raise GitError(detail or "写入工作区文件失败。")
        for key in (
            "remote.origin.promisor",
            "remote.origin.partialclonefilter",
            "extensions.partialclone",
        ):
            _run_git_capture(git_executable, target_dir, ["config", "--unset-all", key])
        _run_git_capture(
            git_executable, target_dir, ["config", "core.repositoryformatversion", "0"]
        )
        report("下载完成", percent=100, eta="0秒")
        return target_dir
    finally:
        finished.set()
        if ACTIVE_DOWNLOAD is procs:
            ACTIVE_DOWNLOAD = None
        remove_tree_quiet(workers_root)


def _standard_clone(
    platform,
    token,
    repo_name,
    target_dir,
    git_executable,
    url,
    progress_callback=None,
    cancel_event=None,
    auth_env=None,
):
    global ACTIVE_DOWNLOAD
    if cancel_event is not None and cancel_event.is_set():
        raise DownloadStoppedError("下载已停止。可点击“重新下载”在原目录重新下载。")
    try:
        process = subprocess.Popen(
            [
                git_executable,
                "-c",
                "credential.helper=",
                "clone",
                "--progress",
                "--depth",
                "1",
                "--single-branch",
                "--branch",
                "main",
                url,
                str(target_dir),
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=_remote_git_env(auth_env),
            creationflags=CREATE_NO_WINDOW,
        )
    except OSError as exc:
        raise GitError(f"无法启动 Git 下载：{exc}") from exc
    ACTIVE_DOWNLOAD = process
    if progress_callback is not None:
        def scan_loop():
            while process.poll() is None:
                total_size, files = scan_download_files(target_dir)
                progress_callback({
                    "repo": repo_name,
                    "phase": "正在下载或写入文件",
                    "percent": None,
                    "size": "",
                    "speed": "",
                    "count": "",
                    "downloaded_size": format_size(total_size),
                    "files": files,
                })
                time.sleep(0.5)
        threading.Thread(target=scan_loop, daemon=True).start()
    stderr_lines = []
    if process.stderr is not None:
        for line in iter(process.stderr.readline, ""):
            if cancel_event is not None and cancel_event.is_set():
                process.terminate()
                break
            stderr_lines.append(line)
            progress = parse_git_download_progress(line, repo_name)
            if progress is not None:
                total_size, files = scan_download_files(target_dir)
                progress["downloaded_size"] = format_size(total_size)
                progress["files"] = files
                if progress_callback is not None:
                    progress_callback(progress)

    stdout = process.stdout.read() if process.stdout is not None else ""
    returncode = process.wait()
    if ACTIVE_DOWNLOAD is process:
        ACTIVE_DOWNLOAD = None
    if cancel_event is not None and cancel_event.is_set():
        raise DownloadStoppedError("下载已停止。可点击“重新下载”在原目录重新下载。")
    result = subprocess.CompletedProcess(
        process.args,
        returncode,
        stdout,
        "\n".join(stderr_lines),
    )
    if result.returncode != 0:
        detail = _scrub_secrets((result.stderr or result.stdout).strip(), token)
        log_event(f"远端下载失败：平台={platform}，仓库={repo_name}，目标={target_dir}")
        raise GitError(detail or f"从 {PLATFORM_SPECS[platform]['label']} 下载失败（退出码 {result.returncode}）。")
    return target_dir


def _sparse_clone_subdir(
    platform,
    token,
    repo_name,
    target_dir,
    git_executable,
    url,
    subdir,
    auth_env=None,
):
    """按子目录稀疏检出（只下载指定文件夹，节省流量）。不支持时返回 None 回退标准下载。"""
    clean_subdir = normalize_remote_subdir(subdir)
    if not clean_subdir:
        return None
    target_dir.mkdir(parents=True, exist_ok=True)
    res = subprocess.run(
        [
            git_executable,
            "-c",
            "credential.helper=",
            "clone",
            "--depth",
            "1",
            "--single-branch",
            "--branch",
            "main",
            "--filter=blob:none",
            "--no-checkout",
            url,
            str(target_dir),
        ],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=_remote_git_env(auth_env),
        creationflags=CREATE_NO_WINDOW,
        timeout=600,
    )
    if res.returncode != 0:
        return None
    sc_init = subprocess.run(
        [git_executable, "-C", str(target_dir), "sparse-checkout", "init", "--cone"],
        capture_output=True,
        creationflags=CREATE_NO_WINDOW,
        timeout=60,
    )
    if sc_init.returncode != 0:
        return None
    sc_set = subprocess.run(
        [git_executable, "-C", str(target_dir), "sparse-checkout", "set", clean_subdir],
        capture_output=True,
        creationflags=CREATE_NO_WINDOW,
        timeout=60,
    )
    if sc_set.returncode != 0:
        return None
    co = subprocess.run(
        [git_executable, "-C", str(target_dir), "checkout", "main"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=_remote_git_env(auth_env),
        creationflags=CREATE_NO_WINDOW,
        timeout=600,
    )
    if co.returncode != 0:
        detail = _scrub_secrets((co.stderr or co.stdout).strip(), token)
        raise GitError(f"检出子目录“{clean_subdir}”失败：\n{detail}")
    return target_dir


def clone_remote_repo(
    platform,
    token,
    repo_name,
    target_dir,
    clear_target=False,
    progress_callback=None,
    cancel_event=None,
    subdir="",
):
    global LAST_DOWNLOAD_TARGET, LAST_DOWNLOAD_REPO, LAST_DOWNLOAD_PLATFORM
    if platform == "codeup":
        org_id = _codeup_resolve_org_id(token)
        repo_dict = _codeup_find_repo(token, org_id, repo_name)
        if repo_dict is None:
            raise GitError(f"在阿里云效 Codeup 组织“{org_id}”中未找到仓库“{repo_name}”。")
        owner = org_id
        url, auth_env = _codeup_git_auth(token, repo_dict, org_id, repo_name)
    else:
        auth_user = derive_owner(platform, token)
        if "/" in str(repo_name):
            owner, repo_name = str(repo_name).split("/", 1)
            owner = owner.strip()
            repo_name = repo_name.strip()
        else:
            owner = auth_user
        url, auth_env = _remote_git_auth(platform, owner, token, repo_name, username=auth_user)
    git_executable = find_git_executable()
    if git_executable is None:
        raise GitError(
            "找不到 Git。请安装 Git，或将便携版 Git 放到工程目录下的 tools\\git。"
        )
    try:
        target_dir.parent.mkdir(parents=True, exist_ok=True)
    except OSError as exc:
        raise GitError(f"无法创建保存目录：{exc}") from exc
    if clear_target and target_dir.exists():
        if target_dir.resolve() == Path(target_dir.anchor).resolve():
            raise GitError("禁止清空磁盘根目录。")
        if target_dir.is_symlink():
            raise GitError("目标目录是符号链接，不允许自动清空。")
        clear_directory(target_dir)
    log_event(f"开始远端下载：平台={platform}，仓库={repo_name}，目标={target_dir}")
    LAST_DOWNLOAD_TARGET = target_dir
    LAST_DOWNLOAD_REPO = repo_name
    LAST_DOWNLOAD_PLATFORM = platform
    state = load_state()
    state["download_resume_target"] = str(target_dir)
    state["download_resume_repo"] = repo_name
    state["download_resume_platform"] = platform
    save_state(state)
    result = None
    clean_subdir = normalize_remote_subdir(subdir) if subdir else ""
    if clean_subdir:
        try:
            result = _sparse_clone_subdir(
                platform,
                token,
                repo_name,
                target_dir,
                git_executable,
                url,
                clean_subdir,
                auth_env=auth_env,
            )
        except GitError:
            raise
        if result is not None:
            log_event(f"按子目录下载完成：仓库={repo_name}，子目录={clean_subdir}，目标={target_dir}")
            return result
        if target_dir.exists():
            clear_directory(target_dir)
    try:
        result = _parallel_clone(
            platform,
            token,
            repo_name,
            target_dir,
            git_executable,
            url,
            progress_callback=progress_callback,
            cancel_event=cancel_event,
            auth_env=auth_env,
        )
    except DownloadStoppedError:
        raise
    except GitError as exc:
        log_event(f"并行下载失败，改用标准下载：平台={platform}，仓库={repo_name}，原因={exc}")
        result = None
    if result is None:
        if target_dir.exists():
            clear_directory(target_dir)
        result = _standard_clone(
            platform,
            token,
            repo_name,
            target_dir,
            git_executable,
            url,
            progress_callback=progress_callback,
            cancel_event=cancel_event,
            auth_env=auth_env,
        )
    log_event(f"远端下载完成：平台={platform}，仓库={repo_name}，目标={target_dir}")
    return result


def resume_remote_repo(
    platform,
    token,
    repo_name,
    target_dir,
    progress_callback=None,
    cancel_event=None,
):
    if not (target_dir / ".git").is_dir():
        raise GitError("目标目录不是可重新下载的未完成克隆目录。")
    return clone_remote_repo(
        platform,
        token,
        repo_name,
        target_dir,
        clear_target=True,
        progress_callback=progress_callback,
        cancel_event=cancel_event,
    )


def normalize_public_repo_url(url):
    text = (url or "").strip()
    if not text:
        raise GitError("请输入公开仓库地址。")
    parsed = urllib.parse.urlparse(text)
    if parsed.scheme.lower() not in ("http", "https") or not parsed.netloc:
        raise GitError("请输入以 https:// 或 http:// 开头的公开仓库地址。")
    if parsed.username or parsed.password:
        raise GitError("公开仓库地址不要包含账号或令牌。")
    if not parsed.path.rstrip("/"):
        raise GitError("地址中缺少仓库名。")
    return text.rstrip("/")


def derive_repo_name_from_url(url):
    parsed = urllib.parse.urlparse(url)
    name = parsed.path.rstrip("/").rsplit("/", 1)[-1]
    if name.lower().endswith(".git"):
        name = name[:-4]
    name = urllib.parse.unquote(name)
    if not name:
        raise GitError("无法从地址中识别仓库名。")
    return sanitize_repo_name(name)


def clone_public_repo(
    repo_url,
    target_dir,
    clear_target=False,
    progress_callback=None,
    cancel_event=None,
):
    global ACTIVE_DOWNLOAD
    repo_name = derive_repo_name_from_url(repo_url)
    target_dir = Path(target_dir)
    git_executable = find_git_executable()
    if git_executable is None:
        raise GitError(
            "找不到 Git。请安装 Git，或将便携版 Git 放到工程目录下的 tools\\git。"
        )
    if target_dir.exists():
        if target_dir.resolve() == Path(target_dir.anchor).resolve():
            raise GitError("禁止清空磁盘根目录。")
        if target_dir.is_symlink():
            raise GitError("目标目录是符号链接，不允许自动清空。")
        if any(target_dir.iterdir()):
            if not clear_target:
                raise GitError(f"目标目录不是空目录：{target_dir}")
            clear_directory(target_dir)
    try:
        target_dir.parent.mkdir(parents=True, exist_ok=True)
    except OSError as exc:
        raise GitError(f"无法创建保存目录：{exc}") from exc

    log_event(f"开始从分享地址下载：仓库={repo_name}，目标={target_dir}")
    if progress_callback is not None:
        progress_callback({
            "repo": repo_name,
            "phase": "正在准备克隆",
            "percent": 0,
            "size": "",
            "speed": "",
            "count": "",
            "eta": "",
            "files": [],
            "direction": "download",
        })
    try:
        process = subprocess.Popen(
            [
                git_executable,
                "-c",
                "credential.helper=",
                "clone",
                "--progress",
                "--branch",
                "main",
                "--single-branch",
                repo_url,
                str(target_dir),
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=_remote_git_env(),
            creationflags=CREATE_NO_WINDOW,
        )
    except OSError as exc:
        raise GitError(f"无法启动 Git 下载：{exc}") from exc
    ACTIVE_DOWNLOAD = process
    if progress_callback is not None:
        def scan_loop():
            while process.poll() is None:
                total_size, files = scan_download_files(target_dir)
                progress_callback({
                    "repo": repo_name,
                    "phase": "正在下载或写入文件",
                    "percent": None,
                    "size": "",
                    "speed": "",
                    "count": "",
                    "downloaded_size": format_size(total_size),
                    "files": files,
                    "direction": "download",
                })
                time.sleep(0.5)
        threading.Thread(target=scan_loop, daemon=True).start()

    stderr_lines = []
    if process.stderr is not None:
        for line in iter(process.stderr.readline, ""):
            if cancel_event is not None and cancel_event.is_set():
                process.terminate()
                break
            stderr_lines.append(line)
            progress = parse_git_download_progress(line, repo_name)
            if progress is not None:
                total_size, files = scan_download_files(target_dir)
                progress["downloaded_size"] = format_size(total_size)
                progress["files"] = files
                progress["direction"] = "download"
                if progress_callback is not None:
                    progress_callback(progress)

    stdout = process.stdout.read() if process.stdout is not None else ""
    returncode = process.wait()
    if ACTIVE_DOWNLOAD is process:
        ACTIVE_DOWNLOAD = None
    if cancel_event is not None and cancel_event.is_set():
        raise DownloadStoppedError("下载已停止。可点击“重新下载”在原目录重新下载。")
    if returncode != 0:
        detail = (("".join(stderr_lines) or stdout).strip())
        lower_detail = detail.lower()
        if any(
            marker in lower_detail
            for marker in (
                "could not read username",
                "terminal prompts disabled",
                "authentication failed",
                "repository not found",
                "403",
                "401",
            )
        ):
            message = (
                f"无法以公开方式下载仓库“{repo_name}”。\n"
                "请确认该仓库已设为公开，并检查地址是否正确；私有仓库不能通过分享地址匿名下载。\n\n"
                f"{detail}"
            )
        else:
            message = detail or f"从分享地址下载失败（退出码 {returncode}）。"
        log_event(f"分享地址下载失败：仓库={repo_name}，目标={target_dir}")
        raise GitError(message)
    log_event(f"分享地址下载完成：仓库={repo_name}，目标={target_dir}")
    if progress_callback is not None:
        progress_callback({
            "repo": repo_name,
            "phase": "下载完成",
            "percent": 100,
            "size": "",
            "speed": "",
            "count": "",
            "eta": "0秒",
            "direction": "download",
        })
    return target_dir.resolve()


def find_app_icon():
    candidates = []
    meipass = getattr(sys, "_MEIPASS", None)
    if meipass:
        candidates.append(Path(meipass) / "Git工程版本管理.ico")
    candidates.append(APP_DIR / "Git工程版本管理.ico")
    for candidate in candidates:
        if candidate.is_file():
            return candidate
    return None


class GitGui(tk.Tk):
    def __init__(self):
        super().__init__()
        self._apply_window_icon()
        ensure_log_file()
        log_event("程序启动")
        self.last_download_percent = None
        self.last_download_size = None
        self.last_download_speed = None
        self.last_download_size_bytes = None
        self.last_download_speed_bytes = None

        # 安全角色状态（启用保护后默认普通成员）
        self.role = "member" if is_security_enabled() else "admin"
        self.operator_name = ""
        self._auto_lock_job = None
        self._sync_global_session()

        # 工程登记表（支持多工程分组与批量备份）
        self.registry = load_projects_registry()
        selected_project = load_selected_project()
        if selected_project is not None and selected_project.is_dir():
            upsert_registry_project(selected_project)
            self.registry = load_projects_registry()
        self.projects = self._registry_project_paths()
        if selected_project is not None and selected_project.is_dir():
            self.current_project = selected_project
        elif self.projects:
            self.current_project = self.projects[0]
        else:
            self.current_project = None
        if self.current_project is not None and not load_state().get("selected_project"):
            save_selected_project(self.current_project)
        set_active_project(self.current_project)
        if self.current_project is not None:
            self.title(format_app_title(self.current_project.name))
            if WORKSPACE_ROOT is not None and not load_state().get("workspace"):
                save_workspace(WORKSPACE_ROOT)
        else:
            self.title(format_app_title("请选择备份工程"))
        # 根据屏幕高度自适应初始窗口大小，保证所有功能区都能直接看到
        screen_height = self.winfo_screenheight()
        window_height = min(840, max(720, screen_height - 40))
        self.geometry(f"1200x{window_height}")
        self.minsize(1040, 720)

        self.versions = []
        self.selected_commit = None
        self.busy = False
        self.worker_results = queue.Queue()
        self.worker_generation = 0
        self.download_progress_queue = queue.Queue()
        self._download_previous_project = None
        self._closing = False
        self.batch_checked_ids = set()
        self.batch_summaries = []
        self._batch_row_by_id = {}

        self._build_ui()
        self._update_role_ui()
        self.protocol("WM_DELETE_WINDOW", self._on_close)
        if self.current_project is not None:
            self.refresh()
        else:
            self._set_busy(False)
            self.progress.configure(text="请点击“选择备份工程...”选择要备份的工程")
        self._drain_download_progress()
        self.after(0, self._check_background_clone_results)
        self.after(150, self._check_legacy_token_migration)
        self.after(200, self._refresh_batch_overview)

    def _sync_global_session(self):
        global _SESSION_ROLE, _SESSION_OPERATOR
        _SESSION_ROLE = self.role
        _SESSION_OPERATOR = self.operator_name

    def _registry_project_paths(self):
        paths = []
        for item in self.registry.get("projects") or []:
            p = Path(item["path"])
            if p not in paths:
                paths.append(p)
        return paths

    def _sync_project_combo(self):
        self.registry = load_projects_registry()
        self.projects = self._registry_project_paths()
        names = [p.name for p in self.projects]
        self.project_combo.configure(values=names)
        if self.current_project is not None:
            self.project_var.set(self.current_project.name)
        elif not names:
            self.project_var.set("")

    def _apply_window_icon(self):
        icon = find_app_icon()
        if icon is None:
            return
        try:
            self.iconbitmap(str(icon))
        except (tk.TclError, OSError):
            pass
        try:
            self.iconbitmap(default=str(icon))
        except (tk.TclError, OSError):
            pass

    def _build_ui(self):
        style = ttk.Style(self)
        style.theme_use("clam")
        style.configure("Title.TLabel", font=("Microsoft YaHei UI", 18, "bold"))
        style.configure("Section.TLabelframe.Label", font=("Microsoft YaHei UI", 10, "bold"))
        style.configure("TButton", font=("Microsoft YaHei UI", 9, "bold"))
        select_bg = "#b7e4c7"
        select_fg = "#1b5e20"
        style.map(
            "Treeview",
            background=[("selected", select_bg)],
            foreground=[("selected", select_fg)],
        )
        style.map(
            "TButton",
            background=[
                ("disabled", "#e6e8ea"),
                ("active", "#c8e6c9"),
                ("pressed", "#95d5b2"),
            ],
            foreground=[
                ("disabled", "#9aa0a6"),
                ("active", select_fg),
                ("pressed", select_fg),
            ],
        )
        style.map(
            "TCheckbutton",
            background=[("selected", select_bg)],
            foreground=[("selected", select_fg)],
        )
        style.map(
            "TRadiobutton",
            background=[("selected", select_bg)],
            foreground=[("selected", select_fg)],
        )
        style.map(
            "TEntry",
            selectbackground=[("!disabled", select_bg)],
            selectforeground=[("!disabled", select_fg)],
        )
        self.option_add("*TCombobox*Listbox.selectBackground", select_bg)
        self.option_add("*TCombobox*Listbox.selectForeground", select_fg)
        self.option_add("*Entry.selectBackground", select_bg)
        self.option_add("*Entry.selectForeground", select_fg)
        self.option_add("*Text.selectBackground", select_bg)
        self.option_add("*Text.selectForeground", select_fg)

        header = ttk.Frame(self, padding=(18, 8, 18, 4))
        header.pack(fill="x")

        project_bar = ttk.Frame(header)
        project_bar.pack(fill="x")
        ttk.Label(project_bar, text="当前工程：").pack(side="left")
        self.project_var = tk.StringVar(
            value=self.current_project.name if self.current_project is not None else ""
        )
        self.project_combo = ttk.Combobox(
            project_bar,
            textvariable=self.project_var,
            values=[path.name for path in self.projects],
            state="readonly",
            width=24,
        )
        self.project_combo.pack(side="left")
        self.project_combo.bind("<<ComboboxSelected>>", self._on_project_changed)
        self.choose_button = ttk.Button(
            project_bar, text="选择备份工程...", command=self._choose_workspace
        )
        self.choose_button.pack(side="left", padx=(8, 0))
        self.remote_manage_button = ttk.Button(
            project_bar, text="远端仓库管理...", command=self._manage_remote_repos
        )
        self.remote_manage_button.pack(side="left", padx=(8, 0))
        self.audit_button = ttk.Button(
            project_bar, text="审计日志", command=self._open_audit_log
        )
        self.audit_button.pack(side="right")
        self.security_button = ttk.Button(
            project_bar, text="安全设置...", command=self._open_security_settings
        )
        self.security_button.pack(side="right", padx=(0, 6))
        self.role_action_button = ttk.Button(
            project_bar, text="管理员解锁", command=self._toggle_admin_role
        )
        self.role_action_button.pack(side="right", padx=(0, 6))
        self.role_badge = ttk.Label(
            project_bar,
            text="未启用保护",
            foreground=HINT_COLOR,
            font=HINT_FONT,
        )
        self.role_badge.pack(side="right", padx=(0, 8))
        ttk.Label(
            project_bar,
            text=f"版本：{APP_VERSION}",
            foreground=HINT_COLOR,
            font=HINT_FONT,
        ).pack(side="right", padx=(0, 12))

        # 固定底栏，避免小屏窗口裁切进度条与当前工程状态
        footer = ttk.Frame(self)
        footer.pack(side="bottom", fill="x", padx=18, pady=(0, 8))
        self.progress = ttk.Label(footer, text="", foreground=HINT_COLOR, font=HINT_FONT)
        self.progress.pack(side="left", fill="x", expand=True)
        self.progress_bar = ttk.Progressbar(
            footer, mode="indeterminate", length=220
        )
        self.progress_bar.pack(side="right", padx=(10, 0))

        self.notebook = ttk.Notebook(self)
        self.notebook.pack(fill="both", expand=True, padx=18, pady=(6, 6))

        single_tab = ttk.Frame(self.notebook, padding=(6, 8, 6, 6))
        batch_tab = ttk.Frame(self.notebook, padding=(8, 8, 8, 8))
        self.notebook.add(single_tab, text=" 单工程备份 ")
        self.notebook.add(batch_tab, text=" 工程总览与批量备份 ")

        body = ttk.Panedwindow(single_tab, orient="horizontal")
        body.pack(fill="both", expand=True)

        self._build_batch_tab(batch_tab)

        left = ttk.Frame(body, padding=(0, 0, 8, 0))
        right = ttk.Frame(body, padding=(8, 0, 0, 0))
        body.add(left, weight=1)
        body.add(right, weight=2)

        right_inner = ttk.Frame(right)
        right_inner.pack(fill="both", expand=True)

        list_frame = ttk.LabelFrame(left, text="版本目录", style="Section.TLabelframe")
        list_frame.pack(fill="both", expand=True)

        tree_wrap = ttk.Frame(list_frame)
        tree_wrap.pack(fill="both", expand=True, padx=8, pady=8)
        columns = ("date", "description", "status")
        self.tree = ttk.Treeview(tree_wrap, columns=columns, show="headings", selectmode="browse")
        self.tree.heading("date", text="日期")
        self.tree.heading("description", text="备份说明")
        self.tree.heading("status", text="技术状态")
        self.tree.column("date", width=142, minwidth=130, anchor="w")
        self.tree.column("description", width=200, minwidth=150, anchor="w")
        self.tree.column("status", width=160, minwidth=120, anchor="w")
        tree_yscroll = ttk.Scrollbar(tree_wrap, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=tree_yscroll.set)
        self.tree.pack(side="left", fill="both", expand=True)
        tree_yscroll.pack(side="right", fill="y")
        self.tree.bind("<<TreeviewSelect>>", self._on_select)

        list_buttons = ttk.Frame(left)
        list_buttons.pack(fill="x", pady=(8, 0))
        self.refresh_button = ttk.Button(list_buttons, text="刷新版本", command=self.refresh)
        self.refresh_button.pack(side="left")
        self.open_button = ttk.Button(
            list_buttons, text="打开工程目录", command=self._open_root
        )
        self.open_button.pack(side="right")

        detail_frame = ttk.LabelFrame(right_inner, text="版本详情", style="Section.TLabelframe")
        detail_frame.pack(fill="x")
        self.detail = tk.Text(
            detail_frame,
            height=3,
            width=1,
            wrap="word",
            font=("Microsoft YaHei UI", 9),
            state="disabled",
        )
        self.detail.pack(fill="x", padx=8, pady=6)

        backup_frame = ttk.LabelFrame(right_inner, text="新备份", style="Section.TLabelframe")
        backup_frame.pack(fill="x", pady=(6, 0))

        ttk.Label(backup_frame, text="说明").grid(
            row=0, column=0, sticky="w", padx=8, pady=(6, 3)
        )
        self.description = ttk.Entry(backup_frame)
        self.description.grid(row=0, column=1, sticky="ew", padx=6, pady=(6, 3))

        self.create_button = ttk.Button(
            backup_frame, text="创建备份", command=self._create_backup
        )
        self.create_button.grid(row=0, column=2, sticky="e", padx=(4, 8), pady=(6, 3))

        ttk.Label(backup_frame, text="状态").grid(
            row=1, column=0, sticky="nw", padx=8, pady=(2, 6)
        )
        self.status_info = tk.Text(backup_frame, height=1, width=1, wrap="word")
        self.status_info.grid(row=1, column=1, columnspan=2, sticky="ew", padx=(6, 8), pady=(2, 6))
        backup_frame.columnconfigure(1, weight=1)

        action_frame = ttk.LabelFrame(right_inner, text="版本操作", style="Section.TLabelframe")
        action_frame.pack(fill="x", pady=(6, 0))
        ttk.Label(
            action_frame,
            text="恢复前自动留安全分支；删除仅移除历史，保留本地文件。",
            foreground=HINT_COLOR,
            font=HINT_FONT,
        ).pack(anchor="w", padx=8, pady=(5, 3))
        action_buttons = ttk.Frame(action_frame)
        action_buttons.pack(fill="x", padx=8, pady=(2, 7))
        self.restore_button = ttk.Button(
            action_buttons,
            text="恢复选中版本",
            command=self._restore_selected,
        )
        self.restore_button.pack(side="right")
        self.delete_button = ttk.Button(
            action_buttons,
            text="删除选中版本",
            command=self._delete_selected,
        )
        self.delete_button.pack(side="right", padx=(0, 8))
        self.delete_all_button = ttk.Button(
            action_buttons,
            text="删除全部备份",
            command=self._delete_all_local_versions,
        )
        self.delete_all_button.pack(side="right", padx=(0, 8))

        remote_frame = ttk.LabelFrame(right_inner, text="远端备份（Gitee / GitHub / 阿里云效）", style="Section.TLabelframe")
        remote_frame.pack(fill="x", pady=(6, 0))
        ttk.Label(
            remote_frame,
            text="默认安全推送，遇远端更新自动拦截。",
            foreground=HINT_COLOR,
            font=HINT_FONT,
        ).pack(anchor="w", padx=8, pady=(5, 4))
        remote_buttons = ttk.Frame(remote_frame)
        remote_buttons.pack(fill="x", padx=8, pady=(0, 5))
        self.remote_config_button = ttk.Button(
            remote_buttons, text="远端设置...", command=self._configure_remote
        )
        self.remote_config_button.pack(side="left")
        self.remote_push_button = ttk.Button(
            remote_buttons, text="备份到远端...", command=self._push_remote
        )
        self.remote_push_button.pack(side="left", padx=(8, 0))
        self.remote_pull_button = ttk.Button(
            remote_buttons, text="从远端下载...", command=self._restore_remote
        )
        self.remote_pull_button.pack(side="left", padx=(8, 0))
        self.remote_resume_button = ttk.Button(
            remote_buttons, text="重新下载", command=self._resume_remote_download
        )
        self.remote_resume_button.pack(side="left", padx=(8, 0))
        self.remote_stop_button = ttk.Button(
            remote_buttons, text="停止下载", command=self._stop_remote_download
        )
        self.remote_stop_button.pack(side="left", padx=(8, 0))
        public_buttons = ttk.Frame(remote_frame)
        public_buttons.pack(fill="x", padx=8, pady=(0, 5))
        self.public_download_button = ttk.Button(
            public_buttons, text="从分享地址下载...", command=self._restore_public_share
        )
        self.public_download_button.pack(side="left")
        ttk.Label(
            public_buttons,
            text="免令牌下载公开仓库；更新请在「远端仓库管理...」操作",
            foreground=HINT_COLOR,
            font=HINT_FONT,
        ).pack(side="left", padx=(10, 0))
        self.remote_status = ttk.Label(
            remote_frame, text="", foreground=HINT_COLOR, font=HINT_FONT
        )
        self.remote_status.pack(anchor="w", padx=8, pady=(0, 5))
        download_metrics = ttk.Frame(remote_frame)
        download_metrics.pack(fill="x", padx=8, pady=(0, 4))
        self.download_percent_label = ttk.Label(
            download_metrics,
            text="百分比：--",
            width=14,
            anchor="w",
            foreground=HINT_COLOR,
            font=HINT_FONT,
        )
        self.download_percent_label.pack(side="left")
        self.download_size_label = ttk.Label(
            download_metrics,
            text="已下载：--",
            width=18,
            anchor="w",
            foreground=HINT_COLOR,
            font=HINT_FONT,
        )
        self.download_size_label.pack(side="left", padx=(10, 0))
        self.download_speed_label = ttk.Label(
            download_metrics,
            text="速率：--",
            width=16,
            anchor="w",
            foreground=HINT_COLOR,
            font=HINT_FONT,
        )
        self.download_speed_label.pack(side="left", padx=(10, 0))
        self.download_eta_label = ttk.Label(
            download_metrics,
            text="剩余时间：--",
            width=16,
            anchor="w",
            foreground=HINT_COLOR,
            font=HINT_FONT,
        )
        self.download_eta_label.pack(side="left", padx=(10, 0))
        self.download_file_label = ttk.Label(
            remote_frame,
            text="正在下载的文件：--",
            width=66,
            anchor="w",
            foreground=HINT_COLOR,
            font=HINT_FONT,
        )
        self.download_file_label.pack(anchor="w", padx=8, pady=(0, 6))
        self._update_remote_status()

        status_frame = ttk.LabelFrame(right_inner, text="当前工程状态", style="Section.TLabelframe")
        status_frame.pack(fill="both", expand=True, pady=(6, 0))
        self.status = tk.Text(
            status_frame,
            height=4,
            width=1,
            wrap="word",
            font=("Consolas", 9),
            state="disabled",
        )
        self.status.pack(fill="both", expand=True, padx=8, pady=6)

    def _set_text(self, widget, text):
        widget.configure(state="normal")
        widget.delete("1.0", "end")
        widget.insert("1.0", text)
        widget.configure(state="disabled")

    def _activate_project(self, path):
        self.current_project = path
        set_active_project(path)
        save_selected_project(path)
        self.project_var.set(path.name)
        self.title(format_app_title(path.name))
        self.versions = []
        self.selected_commit = None
        for item in self.tree.get_children():
            self.tree.delete(item)
        self._set_text(self.status, "")
        self._show_empty_detail()
        self.progress.configure(text=f"已切换到工程：{path.name}，目录：{path}")
        self.refresh()

    def _on_project_changed(self, _event):
        if self.busy:
            self.project_var.set(
                self.current_project.name if self.current_project is not None else ""
            )
            return
        selected_name = self.project_var.get()
        selected_path = next(
            (path for path in self.projects if path.name == selected_name), None
        )
        if selected_path is None or selected_path == self.current_project:
            return
        self._activate_project(selected_path)

    def _choose_workspace(self):
        if self.busy:
            return
        initial_dir = str(WORKSPACE_ROOT or APP_DIR)
        selected = filedialog.askdirectory(
            parent=self,
            title="选择要备份的工程目录",
            initialdir=initial_dir,
        )
        if not selected:
            return
        target = Path(selected).resolve()
        if not target.is_dir():
            messagebox.showwarning("目录无效", "请选择一个有效的工程目录。")
            return
        if target.parent == target:
            messagebox.showwarning(
                "目录无效", "请选择具体的备份工程，而不是磁盘根目录。"
            )
            return
        save_workspace(target.parent)
        save_selected_project(target)
        upsert_registry_project(target)
        self._sync_project_combo()
        self._activate_project(target)
        self._refresh_batch_overview()

    # ==================== 角色权限、高危确认、审计日志 ====================

    def _is_admin(self):
        return (not is_security_enabled()) or self.role == "admin"

    def _update_role_ui(self):
        if not is_security_enabled():
            self.role = "admin"
            self.role_badge.configure(text="未启用保护", foreground="#8a5a00")
            self.role_action_button.configure(text="设置密码保护")
        elif self.role == "admin":
            self.role_badge.configure(text="当前：管理员", foreground="#1b5e20")
            self.role_action_button.configure(text="锁定为普通成员")
        else:
            self.role_badge.configure(text="当前：普通成员", foreground="#5f6368")
            self.role_action_button.configure(text="管理员解锁")
        self._sync_global_session()
        if not self.busy:
            self._apply_role_button_states()

    def _apply_role_button_states(self):
        admin_state = "normal" if self._is_admin() else "disabled"
        for btn in (
            self.delete_button,
            self.delete_all_button,
            self.remote_config_button,
        ):
            btn.configure(state=admin_state)

    def _cancel_auto_lock(self):
        if self._auto_lock_job is not None:
            try:
                self.after_cancel(self._auto_lock_job)
            except tk.TclError:
                pass
            self._auto_lock_job = None

    def _schedule_auto_lock(self):
        self._cancel_auto_lock()
        if not is_security_enabled() or self.role != "admin":
            return
        minutes = load_security_config().get("auto_lock_minutes", 15)
        self._auto_lock_job = self.after(int(minutes * 60 * 1000), self._auto_lock_timeout)

    def _auto_lock_timeout(self):
        self._auto_lock_job = None
        if is_security_enabled() and self.role == "admin":
            self.role = "member"
            self._update_role_ui()
            record_audit("自动锁定", "success", detail="超时自动退回普通成员模式")
            self.progress.configure(text="管理员会话已超时，已自动切换回普通成员模式。")

    def _toggle_admin_role(self):
        if self.busy:
            return
        if not is_security_enabled():
            self._open_security_settings()
            return
        if self.role == "admin":
            self._cancel_auto_lock()
            self.role = "member"
            self._update_role_ui()
            record_audit("锁定管理员", "success", detail="手动退回普通成员模式")
            self.progress.configure(text="已切换为普通成员模式。")
        else:
            self._prompt_unlock_admin()

    def _prompt_unlock_admin(self, action_label="管理员解锁", parent=None):
        win = tk.Toplevel(parent or self)
        win.title("管理员验证")
        win.transient(parent or self)
        win.grab_set()
        win.resizable(False, False)
        frame = ttk.Frame(win, padding=16)
        frame.pack(fill="both", expand=True)
        ttk.Label(
            frame,
            text=f"执行“{action_label}”需要管理员权限。",
            font=("Microsoft YaHei UI", 10, "bold"),
        ).grid(row=0, column=0, columnspan=2, sticky="w", pady=(0, 8))
        ttk.Label(frame, text="操作人（可选）").grid(row=1, column=0, sticky="w", padx=(0, 8), pady=4)
        op_var = tk.StringVar(value=self.operator_name)
        ttk.Entry(frame, textvariable=op_var, width=26).grid(row=1, column=1, sticky="ew", pady=4)
        ttk.Label(frame, text="管理员密码").grid(row=2, column=0, sticky="w", padx=(0, 8), pady=4)
        pwd_var = tk.StringVar()
        pwd_entry = ttk.Entry(frame, textvariable=pwd_var, width=26, show="*")
        pwd_entry.grid(row=2, column=1, sticky="ew", pady=4)
        err_label = ttk.Label(frame, text="", foreground="#b00020")
        err_label.grid(row=3, column=0, columnspan=2, sticky="w", pady=(2, 4))

        result = {"ok": False}

        def submit(_event=None):
            if verify_admin_password(pwd_var.get()):
                self.operator_name = op_var.get().strip()
                self.role = "admin"
                self._update_role_ui()
                self._schedule_auto_lock()
                record_audit("管理员解锁", "success", detail=f"触发动作：{action_label}")
                result["ok"] = True
                win.destroy()
            else:
                record_audit("管理员解锁", "denied", detail=f"密码错误，触发动作：{action_label}")
                err_label.configure(text="密码错误，请重试。")
                pwd_entry.selection_range(0, "end")

        btns = ttk.Frame(frame)
        btns.grid(row=4, column=0, columnspan=2, sticky="e", pady=(10, 0))
        ttk.Button(btns, text="取消", command=win.destroy).pack(side="right")
        ttk.Button(btns, text="验证并解锁", command=submit).pack(side="right", padx=(0, 8))
        pwd_entry.bind("<Return>", submit)
        pwd_entry.focus_set()
        self.wait_window(win)
        return result["ok"]

    def _require_admin(self, action_label, parent=None):
        if self._is_admin():
            self._schedule_auto_lock()
            return True
        if self._prompt_unlock_admin(action_label=action_label, parent=parent):
            return True
        record_audit(action_label, "denied", detail="普通成员未解锁管理员权限")
        return False

    def _confirm_dangerous_action(
        self,
        title,
        warning,
        action_label,
        project="",
        target_repo="",
        require_password=True,
        require_text="确认",
        parent=None,
    ):
        sec_cfg = load_security_config()
        need_pwd = bool(require_password and is_security_enabled() and sec_cfg.get("require_password_on_danger", True))
        win = tk.Toplevel(parent or self)
        win.title(title)
        win.transient(parent or self)
        win.grab_set()
        win.resizable(False, False)
        frame = ttk.Frame(win, padding=16)
        frame.pack(fill="both", expand=True)

        ttk.Label(
            frame,
            text=f"⚠ 高危操作：{title}",
            foreground="#b00020",
            font=("Microsoft YaHei UI", 10, "bold"),
        ).grid(row=0, column=0, columnspan=2, sticky="w")
        ttk.Label(
            frame,
            text=warning + "\n数据可能无法恢复，请谨慎操作。",
            foreground="#8b0000",
            font=HINT_FONT,
            wraplength=440,
            justify="left",
        ).grid(row=1, column=0, columnspan=2, sticky="w", pady=(8, 8))

        row = 2
        op_var = tk.StringVar(value=self.operator_name)
        ttk.Label(frame, text="操作人姓名").grid(row=row, column=0, sticky="w", padx=(0, 8), pady=3)
        op_entry = ttk.Entry(frame, textvariable=op_var, width=28)
        op_entry.grid(row=row, column=1, sticky="ew", pady=3)
        row += 1

        pwd_var = tk.StringVar()
        if need_pwd:
            ttk.Label(frame, text="管理员密码").grid(row=row, column=0, sticky="w", padx=(0, 8), pady=3)
            ttk.Entry(frame, textvariable=pwd_var, width=28, show="*").grid(
                row=row, column=1, sticky="ew", pady=3
            )
            row += 1

        confirm_var = tk.StringVar()
        if require_text:
            ttk.Label(frame, text=f"请输入“{require_text}”").grid(
                row=row, column=0, sticky="w", padx=(0, 8), pady=3
            )
            confirm_entry = ttk.Entry(frame, textvariable=confirm_var, width=28)
            confirm_entry.grid(row=row, column=1, sticky="ew", pady=3)
            row += 1
        else:
            confirm_entry = None

        err_label = ttk.Label(frame, text="", foreground="#b00020")
        err_label.grid(row=row, column=0, columnspan=2, sticky="w", pady=(2, 0))
        row += 1

        frame.columnconfigure(1, weight=1)
        result = {"ok": False}

        btns = ttk.Frame(frame)
        btns.grid(row=row, column=0, columnspan=2, sticky="e", pady=(10, 0))
        exec_btn = ttk.Button(btns, text="确认执行")
        exec_btn.pack(side="right")
        ttk.Button(btns, text="取消", command=win.destroy).pack(side="right", padx=(0, 8))

        def update_btn_state(*_args):
            ok = True
            if require_text and confirm_var.get().strip() != require_text:
                ok = False
            exec_btn.configure(state="normal" if ok else "disabled")

        confirm_var.trace_add("write", update_btn_state)
        update_btn_state()

        def execute():
            op = op_var.get().strip()
            if is_security_enabled() and sec_cfg.get("require_operator_name", True) and not op:
                err_label.configure(text="请填写操作人姓名（用于审计日志追溯）。")
                return
            if need_pwd and not verify_admin_password(pwd_var.get()):
                record_audit(
                    action_label,
                    "denied",
                    project=project,
                    target_repo=target_repo,
                    detail="高危操作管理员密码验证失败",
                    operator=op,
                )
                err_label.configure(text="管理员密码不正确。")
                return
            if require_text and confirm_var.get().strip() != require_text:
                err_label.configure(text=f"请输入“{require_text}”后再执行。")
                return
            if op:
                self.operator_name = op
                self._sync_global_session()
            result["ok"] = True
            win.destroy()

        exec_btn.configure(command=execute)
        if confirm_entry is not None and op_var.get().strip():
            confirm_entry.focus_set()
        else:
            op_entry.focus_set()
        self.wait_window(win)
        return result["ok"]

    def _open_security_settings(self):
        if self.busy:
            return
        if is_security_enabled() and not self._require_admin("修改安全设置"):
            return
        cfg = load_security_config()
        dialog = tk.Toplevel(self)
        dialog.title("安全与权限设置")
        dialog.transient(self)
        dialog.grab_set()
        dialog.resizable(False, False)
        frame = ttk.Frame(dialog, padding=16)
        frame.pack(fill="both", expand=True)

        ttk.Label(
            frame,
            text="课题组多人共用保护设置（保存在本机 security_config.json，密码经 PBKDF2 哈希保存）",
            foreground=HINT_COLOR,
            font=HINT_FONT,
            wraplength=440,
            justify="left",
        ).grid(row=0, column=0, columnspan=2, sticky="w", pady=(0, 8))

        enabled_var = tk.BooleanVar(value=bool(cfg["enabled"]))
        ttk.Checkbutton(
            frame,
            text="启用角色权限保护（启动默认为普通成员，高危操作需管理员解锁）",
            variable=enabled_var,
        ).grid(row=1, column=0, columnspan=2, sticky="w", pady=3)

        req_pwd_var = tk.BooleanVar(value=bool(cfg["require_password_on_danger"]))
        ttk.Checkbutton(
            frame,
            text="高危操作（删版本/删远端仓库/设为公开）二次校验管理员密码",
            variable=req_pwd_var,
        ).grid(row=2, column=0, columnspan=2, sticky="w", pady=3)

        req_op_var = tk.BooleanVar(value=bool(cfg["require_operator_name"]))
        ttk.Checkbutton(
            frame,
            text="高危操作必填操作人姓名（写入审计日志）",
            variable=req_op_var,
        ).grid(row=3, column=0, columnspan=2, sticky="w", pady=3)

        ttk.Label(frame, text="自动锁定时间（分钟）").grid(row=4, column=0, sticky="w", padx=(0, 8), pady=4)
        lock_var = tk.StringVar(value=str(cfg["auto_lock_minutes"]))
        ttk.Entry(frame, textvariable=lock_var, width=10).grid(row=4, column=1, sticky="w", pady=4)

        ttk.Label(frame, text="新管理员密码（≥6位，留空表示不修改）").grid(
            row=5, column=0, sticky="w", padx=(0, 8), pady=4
        )
        pwd1_var = tk.StringVar()
        ttk.Entry(frame, textvariable=pwd1_var, width=24, show="*").grid(
            row=5, column=1, sticky="ew", pady=4
        )
        ttk.Label(frame, text="重复新密码").grid(row=6, column=0, sticky="w", padx=(0, 8), pady=4)
        pwd2_var = tk.StringVar()
        ttk.Entry(frame, textvariable=pwd2_var, width=24, show="*").grid(
            row=6, column=1, sticky="ew", pady=4
        )

        ttk.Label(
            frame,
            text="提示：客户端密码用于防误操作和追溯；真正的远端防越权仍需在 Gitee 企业空间配置成员角色与保护分支。",
            foreground="#5f6368",
            wraplength=440,
            justify="left",
        ).grid(row=7, column=0, columnspan=2, sticky="w", pady=(8, 0))

        def save():
            try:
                minutes = max(1, min(240, int(lock_var.get().strip() or "15")))
            except ValueError:
                messagebox.showwarning("格式错误", "自动锁定时间必须是整数分钟。", parent=dialog)
                return
            p1, p2 = pwd1_var.get(), pwd2_var.get()
            if enabled_var.get():
                if p1 or not (cfg["password_salt"] and cfg["password_hash"]):
                    if len(p1) < 6:
                        messagebox.showwarning("密码太短", "管理员密码至少需要 6 位。", parent=dialog)
                        return
                    if p1 != p2:
                        messagebox.showwarning("密码不一致", "两次输入的管理员密码不一致。", parent=dialog)
                        return
                    set_admin_password(
                        p1,
                        auto_lock_minutes=minutes,
                        require_password_on_danger=req_pwd_var.get(),
                        require_operator_name=req_op_var.get(),
                    )
                else:
                    cfg["enabled"] = True
                    cfg["auto_lock_minutes"] = minutes
                    cfg["require_password_on_danger"] = req_pwd_var.get()
                    cfg["require_operator_name"] = req_op_var.get()
                    save_security_config(cfg)
                self.role = "admin"
                self._schedule_auto_lock()
                record_audit("更新安全设置", "success", detail="已启用/更新管理员保护")
            else:
                cfg["enabled"] = False
                cfg["auto_lock_minutes"] = minutes
                cfg["require_password_on_danger"] = req_pwd_var.get()
                cfg["require_operator_name"] = req_op_var.get()
                save_security_config(cfg)
                self._cancel_auto_lock()
                record_audit("更新安全设置", "success", detail="已关闭角色保护模式")
            self._update_role_ui()
            dialog.destroy()
            messagebox.showinfo("已保存", "安全设置已更新。")

        btns = ttk.Frame(frame)
        btns.grid(row=8, column=0, columnspan=2, sticky="e", pady=(12, 0))
        ttk.Button(btns, text="取消", command=dialog.destroy).pack(side="right")
        ttk.Button(btns, text="保存", command=save).pack(side="right", padx=(0, 8))

    def _open_audit_log(self):
        dialog = tk.Toplevel(self)
        dialog.title("操作审计日志")
        dialog.transient(self)
        dialog.geometry("940x520")
        dialog.minsize(760, 380)
        frame = ttk.Frame(dialog, padding=12)
        frame.pack(fill="both", expand=True)

        filter_bar = ttk.Frame(frame)
        filter_bar.pack(fill="x", pady=(0, 8))
        ttk.Label(filter_bar, text="关键词筛选：").pack(side="left")
        kw_var = tk.StringVar()
        ttk.Entry(filter_bar, textvariable=kw_var, width=28).pack(side="left", padx=(0, 8))

        cols = ("time", "operator", "role", "action", "project", "target", "result", "detail")
        tree = ttk.Treeview(frame, columns=cols, show="headings")
        headers = (
            ("time", "时间", 145),
            ("operator", "操作人", 90),
            ("role", "角色", 70),
            ("action", "动作", 115),
            ("project", "工程", 110),
            ("target", "远端仓库", 110),
            ("result", "结果", 68),
            ("detail", "详情", 210),
        )
        for key, label, width in headers:
            tree.heading(key, text=label)
            tree.column(key, width=width, minwidth=60, anchor="w")
        yscroll = ttk.Scrollbar(frame, orient="vertical", command=tree.yview)
        tree.configure(yscrollcommand=yscroll.set)
        tree.pack(side="left", fill="both", expand=True)
        yscroll.pack(side="right", fill="y")

        loaded = []

        def reload_entries(*_args):
            nonlocal loaded
            loaded = load_audit_entries(limit=1000)
            kw = kw_var.get().strip().lower()
            for row_id in tree.get_children():
                tree.delete(row_id)
            for item in loaded:
                blob = " ".join(str(item.get(k, "")) for k in cols).lower()
                if kw and kw not in blob:
                    continue
                role_label = "管理员" if item.get("role") == "admin" else "普通成员"
                res_label = {
                    "success": "成功",
                    "failed": "失败",
                    "denied": "拒绝",
                }.get(item.get("result"), str(item.get("result", "")))
                tree.insert(
                    "",
                    "end",
                    values=(
                        item.get("time", ""),
                        item.get("operator", ""),
                        role_label,
                        item.get("action", ""),
                        item.get("project", ""),
                        item.get("target_repo", ""),
                        res_label,
                        item.get("detail", ""),
                    ),
                )

        def export_csv():
            if not self._require_admin("导出审计日志", parent=dialog):
                return
            out_path = filedialog.asksaveasfilename(
                parent=dialog,
                title="导出审计日志 CSV",
                defaultextension=".csv",
                filetypes=[("CSV 文件", "*.csv")],
                initialfile=f"audit_log_{datetime.now().strftime('%Y%m%d_%H%M%S')}.csv",
            )
            if not out_path:
                return
            try:
                with open(out_path, "w", encoding="utf-8-sig", newline="") as fh:
                    writer = csv.writer(fh)
                    writer.writerow(["时间", "Windows用户", "操作人", "角色", "动作", "工程", "远端仓库", "结果", "详情"])
                    for item in loaded:
                        writer.writerow([
                            item.get("time", ""),
                            item.get("windows_user", ""),
                            item.get("operator", ""),
                            item.get("role", ""),
                            item.get("action", ""),
                            item.get("project", ""),
                            item.get("target_repo", ""),
                            item.get("result", ""),
                            item.get("detail", ""),
                        ])
                messagebox.showinfo("导出完成", f"已导出到：{out_path}", parent=dialog)
            except OSError as exc:
                messagebox.showerror("导出失败", str(exc), parent=dialog)

        ttk.Button(filter_bar, text="刷新", command=reload_entries).pack(side="left")
        ttk.Button(filter_bar, text="导出 CSV...", command=export_csv).pack(side="right")
        kw_var.trace_add("write", reload_entries)
        reload_entries()

    def _check_legacy_token_migration(self):
        if has_legacy_plaintext_token_file() and not is_encrypted_remote_storage():
            answer = messagebox.askyesno(
                "发现明文令牌文件",
                f"检测到旧版明文令牌文件 {REMOTE_TOKEN_PATH.name}。\n\n"
                "为防止他人拷走或误提交导致账号泄露，是否立即迁移到 Windows DPAPI 本地加密存储，并安全删除明文文件？",
            )
            if answer:
                try:
                    migrated = migrate_legacy_remote_config()
                    if migrated:
                        record_audit("迁移令牌加密", "success", detail="已迁移至 DPAPI 并删除明文文件")
                        messagebox.showinfo("迁移成功", "令牌已加密保存，旧版明文文件已安全清除。")
                        self._update_remote_status()
                except Exception as exc:
                    record_audit("迁移令牌加密", "failed", detail=str(exc))
                    messagebox.showerror("迁移失败", str(exc))

    # ==================== 工程总览与批量备份页签 ====================

    def _build_batch_tab(self, parent):
        top_bar = ttk.Frame(parent)
        top_bar.pack(fill="x", pady=(0, 8))

        ttk.Label(top_bar, text="分组筛选：").pack(side="left")
        self.batch_group_var = tk.StringVar(value="全部")
        self.batch_group_combo = ttk.Combobox(
            top_bar,
            textvariable=self.batch_group_var,
            values=["全部"],
            state="readonly",
            width=18,
        )
        self.batch_group_combo.pack(side="left", padx=(0, 10))
        self.batch_group_combo.bind("<<ComboboxSelected>>", lambda _e: self._render_batch_tree())

        self.batch_dirty_only_var = tk.BooleanVar(value=False)
        ttk.Checkbutton(
            top_bar,
            text="只看有未备份变更或未同步远端",
            variable=self.batch_dirty_only_var,
            command=self._render_batch_tree,
        ).pack(side="left", padx=(0, 12))

        ttk.Button(top_bar, text="全选当前", command=lambda: self._batch_select_all(True)).pack(side="left")
        ttk.Button(top_bar, text="全不选", command=lambda: self._batch_select_all(False)).pack(
            side="left", padx=(6, 0)
        )
        self.batch_refresh_button = ttk.Button(
            top_bar, text="刷新状态", command=self._refresh_batch_overview
        )
        self.batch_refresh_button.pack(side="right")

        list_frame = ttk.Frame(parent)
        list_frame.pack(fill="both", expand=True)
        cols = ("checked", "group", "name", "remote_name", "last_backup", "changes", "sync_state", "last_result")
        self.batch_tree = ttk.Treeview(list_frame, columns=cols, show="headings", selectmode="browse")
        col_specs = (
            ("checked", "选", 42, "center"),
            ("group", "分组", 115, "w"),
            ("name", "工程名", 160, "w"),
            ("remote_name", "远端仓库名", 160, "w"),
            ("last_backup", "最近本地备份", 145, "w"),
            ("changes", "未备份变更", 88, "center"),
            ("sync_state", "远端同步状态", 170, "w"),
            ("last_result", "上次结果", 180, "w"),
        )
        for key, title, width, anchor in col_specs:
            self.batch_tree.heading(key, text=title)
            self.batch_tree.column(key, width=width, minwidth=40, anchor=anchor)
        yscroll = ttk.Scrollbar(list_frame, orient="vertical", command=self.batch_tree.yview)
        self.batch_tree.configure(yscrollcommand=yscroll.set)
        self.batch_tree.pack(side="left", fill="both", expand=True)
        yscroll.pack(side="right", fill="y")
        self.batch_tree.bind("<Button-1>", self._on_batch_tree_click)
        self.batch_tree.bind("<Double-1>", self._on_batch_tree_double_click)

        hint = ttk.Label(
            parent,
            text="单击“选”勾选；双击行切回单工程。中文目录名自动防撞车。",
            foreground=HINT_COLOR,
            font=HINT_FONT,
        )
        hint.pack(anchor="w", pady=(6, 6))

        btn_bar = ttk.Frame(parent)
        btn_bar.pack(fill="x")
        self.batch_add_button = ttk.Button(
            btn_bar, text="添加工程...", command=self._batch_add_project
        )
        self.batch_add_button.pack(side="left")
        self.batch_scan_button = ttk.Button(
            btn_bar, text="扫描目录批量导入...", command=self._batch_scan_import
        )
        self.batch_scan_button.pack(side="left", padx=(6, 0))
        self.batch_edit_button = ttk.Button(
            btn_bar, text="分组与仓库名...", command=self._batch_edit_selected
        )
        self.batch_edit_button.pack(side="left", padx=(6, 0))
        self.batch_remove_button = ttk.Button(
            btn_bar, text="移出列表", command=self._batch_remove_selected
        )
        self.batch_remove_button.pack(side="left", padx=(6, 0))

        self.batch_all_backup_button = ttk.Button(
            btn_bar, text="全部一键备份", command=lambda: self._run_batch_backup(local=True, remote=True, all_projects=True)
        )
        self.batch_all_backup_button.pack(side="right")
        self.batch_remote_button = ttk.Button(
            btn_bar, text="批量备份到远端", command=lambda: self._run_batch_backup(local=False, remote=True, all_projects=False)
        )
        self.batch_remote_button.pack(side="right", padx=(0, 6))
        self.batch_local_button = ttk.Button(
            btn_bar, text="批量本地备份", command=lambda: self._run_batch_backup(local=True, remote=False, all_projects=False)
        )
        self.batch_local_button.pack(side="right", padx=(0, 6))

    def _refresh_batch_overview(self):
        if self._closing:
            return
        self.registry = load_projects_registry()
        groups = ["全部"] + list(self.registry.get("groups") or [DEFAULT_PROJECT_GROUP])
        self.batch_group_combo.configure(values=groups)
        if self.batch_group_var.get() not in groups:
            self.batch_group_var.set("全部")
        entries = list(self.registry.get("projects") or [])
        summaries = [inspect_project_summary(e) for e in entries]
        self.batch_summaries = summaries
        valid_ids = {item["id"] for item in summaries}
        self.batch_checked_ids = {pid for pid in self.batch_checked_ids if pid in valid_ids}
        self._render_batch_tree()
        self._sync_project_combo()

    def _filtered_batch_summaries(self):
        group_filter = self.batch_group_var.get()
        dirty_only = bool(self.batch_dirty_only_var.get())
        rows = []
        for item in self.batch_summaries:
            if group_filter != "全部" and item.get("group") != group_filter:
                continue
            if dirty_only:
                is_clean_synced = (
                    item.get("dirty_count", 0) == 0
                    and item.get("sync_state") == "已同步"
                )
                if is_clean_synced:
                    continue
            rows.append(item)
        return rows

    def _render_batch_tree(self):
        self._batch_row_by_id = {}
        for iid in self.batch_tree.get_children():
            self.batch_tree.delete(iid)
        for item in self._filtered_batch_summaries():
            pid = item["id"]
            self._batch_row_by_id[pid] = item
            mark = "☑" if pid in self.batch_checked_ids else "☐"
            last_res = item.get("last_backup_result") or "--"
            if item.get("last_backup_error"):
                last_res = f"{last_res}：{item['last_backup_error']}"
            remote_disp = item.get("remote_repo_name", "")
            sub_disp = str(item.get("remote_subdir") or "").strip()
            if sub_disp:
                remote_disp = f"{remote_disp}/{sub_disp}"
            self.batch_tree.insert(
                "",
                "end",
                iid=pid,
                values=(
                    mark,
                    item.get("group", DEFAULT_PROJECT_GROUP),
                    item.get("name", ""),
                    remote_disp,
                    item.get("last_backup", "--"),
                    str(item.get("dirty_count", 0)),
                    item.get("sync_state", ""),
                    last_res,
                ),
            )

    def _on_batch_tree_click(self, event):
        region = self.batch_tree.identify_region(event.x, event.y)
        col = self.batch_tree.identify_column(event.x)
        row_id = self.batch_tree.identify_row(event.y)
        if region == "cell" and col == "#1" and row_id:
            if row_id in self.batch_checked_ids:
                self.batch_checked_ids.remove(row_id)
            else:
                self.batch_checked_ids.add(row_id)
            self._render_batch_tree()

    def _on_batch_tree_double_click(self, _event):
        sel = self.batch_tree.selection()
        if not sel:
            return
        item = self._batch_row_by_id.get(sel[0])
        if not item:
            return
        path = Path(item["path"])
        if not path.is_dir():
            messagebox.showwarning("目录不存在", f"工程目录不存在：{path}")
            return
        self._activate_project(path)
        self.notebook.select(0)

    def _batch_select_all(self, checked):
        visible_ids = [item["id"] for item in self._filtered_batch_summaries()]
        if checked:
            self.batch_checked_ids.update(visible_ids)
        else:
            for pid in visible_ids:
                self.batch_checked_ids.discard(pid)
        self._render_batch_tree()

    def _batch_add_project(self):
        if self.busy:
            return
        selected = filedialog.askdirectory(
            parent=self,
            title="选择要加入列表的工程目录",
            initialdir=str(WORKSPACE_ROOT or APP_DIR),
        )
        if not selected:
            return
        target = Path(selected).resolve()
        if target.parent == target:
            messagebox.showwarning("目录无效", "请选择具体的工程目录，而不是磁盘根目录。")
            return
        group = self.batch_group_var.get()
        if group == "全部":
            group = DEFAULT_PROJECT_GROUP
        upsert_registry_project(target, group=group)
        self._refresh_batch_overview()
        if self.current_project is None:
            self._activate_project(target)

    def _batch_scan_import(self):
        if self.busy:
            return
        selected = filedialog.askdirectory(
            parent=self,
            title="选择包含多个子工程的父目录",
            initialdir=str(WORKSPACE_ROOT or APP_DIR),
        )
        if not selected:
            return
        parent_dir = Path(selected).resolve()
        candidates = list_projects(parent_dir)
        if not candidates:
            messagebox.showinfo("未找到子目录", f"{parent_dir} 下没有可导入的子工程目录。")
            return
        group = parent_dir.name or DEFAULT_PROJECT_GROUP
        for child in candidates:
            upsert_registry_project(child, group=group)
        self._refresh_batch_overview()
        messagebox.showinfo("导入完成", f"已将 {len(candidates)} 个工程导入分组“{group}”。")

    def _batch_edit_selected(self):
        if self.busy:
            return
        sel = self.batch_tree.selection()
        if not sel:
            messagebox.showwarning("未选择工程", "请先在列表中选中一个工程。")
            return
        item = self._batch_row_by_id.get(sel[0])
        if not item:
            return
        win = tk.Toplevel(self)
        win.title("编辑工程分组与远端仓库名")
        win.transient(self)
        win.grab_set()
        win.resizable(False, False)
        frame = ttk.Frame(win, padding=16)
        frame.pack(fill="both", expand=True)

        ttk.Label(frame, text="工程名").grid(row=0, column=0, sticky="w", padx=(0, 8), pady=4)
        ttk.Label(frame, text=item["name"], font=HINT_FONT).grid(row=0, column=1, sticky="w", pady=4)

        ttk.Label(frame, text="所属分组").grid(row=1, column=0, sticky="w", padx=(0, 8), pady=4)
        group_var = tk.StringVar(value=item.get("group", DEFAULT_PROJECT_GROUP))
        ttk.Combobox(
            frame,
            textvariable=group_var,
            values=self.registry.get("groups") or [DEFAULT_PROJECT_GROUP],
            width=28,
        ).grid(row=1, column=1, sticky="ew", pady=4)

        ttk.Label(frame, text="目标仓库").grid(row=2, column=0, sticky="w", padx=(0, 8), pady=4)
        repo_var = tk.StringVar(value=item.get("remote_repo_name", ""))
        repo_combo = ttk.Combobox(frame, textvariable=repo_var, width=24)
        repo_combo.grid(row=2, column=1, sticky="ew", pady=4)

        def refresh_edit_repos():
            cfg = load_remote_config()
            tgs, _errs = build_backup_targets(cfg)
            if not tgs:
                messagebox.showwarning("未配置远端", "请先在“远端设置...”中配置令牌。", parent=win)
                return
            names, errs = fetch_repos_for_targets(tgs, cfg)
            repo_combo.configure(values=names)
            if not names and errs:
                messagebox.showerror("获取失败", errs[0], parent=win)

        ttk.Button(frame, text="刷新", width=6, command=refresh_edit_repos).grid(
            row=2, column=2, padx=(6, 0), pady=4
        )

        ttk.Label(frame, text="子目录（可选）").grid(row=3, column=0, sticky="w", padx=(0, 8), pady=4)
        subdir_var = tk.StringVar(value=item.get("remote_subdir", ""))
        ttk.Entry(frame, textvariable=subdir_var, width=26).grid(
            row=3, column=1, columnspan=2, sticky="ew", pady=4
        )

        ttk.Label(
            frame,
            text="留空传仓库根目录；填写如 实验1 仅更新该文件夹。",
            foreground=HINT_COLOR,
            font=HINT_FONT,
        ).grid(row=4, column=0, columnspan=3, sticky="w", pady=(6, 0))
        frame.columnconfigure(1, weight=1)

        def save():
            rname = repo_var.get().strip().split("/")[-1]
            if not re.fullmatch(r"[A-Za-z0-9._-]+", rname):
                messagebox.showwarning(
                    "仓库名无效", "远端仓库名只能包含字母、数字、点、下划线和短横线。", parent=win
                )
                return
            try:
                rsub = normalize_remote_subdir(subdir_var.get())
            except GitError as exc:
                messagebox.showwarning("子目录无效", str(exc), parent=win)
                return
            upsert_registry_project(
                item["path"],
                group=group_var.get().strip(),
                remote_repo_name=rname,
                remote_subdir=rsub,
            )
            win.destroy()
            self._refresh_batch_overview()

        btns = ttk.Frame(frame)
        btns.grid(row=5, column=0, columnspan=3, sticky="e", pady=(12, 0))
        ttk.Button(btns, text="取消", command=win.destroy).pack(side="right")
        ttk.Button(btns, text="保存", command=save).pack(side="right", padx=(0, 8))

    def _batch_remove_selected(self):
        if self.busy:
            return
        sel = self.batch_tree.selection()
        if not sel:
            messagebox.showwarning("未选择工程", "请先在列表中选中要移出的工程。")
            return
        item = self._batch_row_by_id.get(sel[0])
        if not item:
            return
        if not messagebox.askyesno(
            "移出工程列表",
            f"确定将“{item['name']}”从管理列表中移出吗？\n不会删除磁盘文件或 Git 仓库。",
        ):
            return
        remove_registry_project(item["path"])
        self.batch_checked_ids.discard(item["id"])
        self._refresh_batch_overview()

    def _run_batch_backup(self, local=True, remote=False, all_projects=False):
        if self.busy:
            return
        self.registry = load_projects_registry()
        entries = list(self.registry.get("projects") or [])
        if all_projects:
            selected_entries = entries
        else:
            selected_entries = [e for e in entries if e["id"] in self.batch_checked_ids]
        if not selected_entries:
            messagebox.showwarning("未选择工程", "请先勾选要备份的工程，或使用“全部一键备份”。")
            return
        if remote:
            conflicts = check_remote_name_conflicts(selected_entries)
            if conflicts:
                lines = []
                for rname, items in conflicts.items():
                    names = "、".join(i["name"] for i in items)
                    lines.append(f"仓库名“{rname}”冲突：{names}")
                messagebox.showerror(
                    "远端仓库名冲突",
                    "以下工程映射到同一个远端仓库名，已阻止批量远端备份（请先通过“分组与仓库名...”修改）：\n\n"
                    + "\n".join(lines),
                )
                return
            config = load_remote_config()
            targets, errors = build_backup_targets(config)
            if errors:
                messagebox.showwarning("远端配置不完整", "\n".join(errors))
                return
            if not targets:
                messagebox.showwarning("未选择备份目标", "请先在“远端设置...”中配置并勾选远端目标。")
                return
        else:
            config, targets = {}, []

        mode_label = (
            "全部一键备份（本地+远端）"
            if (all_projects and local and remote)
            else "批量本地+远端备份"
            if (local and remote)
            else "批量远端备份"
            if remote
            else "批量本地备份"
        )
        if not messagebox.askyesno(
            f"确认{mode_label}",
            f"即将对 {len(selected_entries)} 个工程执行“{mode_label}”。\n"
            "无变更的工程将自动跳过本地提交；单个工程失败不会中断其余工程。是否继续？",
        ):
            return

        previous_root = ROOT
        stamp = datetime.now().strftime("%Y-%m-%d %H:%M:%S")

        def task():
            ok_list = []
            skip_list = []
            fail_list = []
            try:
                for entry in selected_entries:
                    path = Path(entry["path"])
                    name = entry["name"]
                    rname = entry.get("remote_repo_name") or sanitize_repo_name(name)
                    rsub = str(entry.get("remote_subdir") or "").strip()
                    target_disp = f"{rname}/{rsub}" if rsub else rname
                    if not path.is_dir():
                        err = "目录不存在"
                        update_registry_project_sync(path, result="失败", error=err)
                        record_audit(mode_label, "failed", project=name, target_repo=target_disp, detail=err)
                        fail_list.append(f"{name}：{err}")
                        continue
                    set_active_project(path)
                    try:
                        did_local = False
                        if local:
                            if not is_repo():
                                initialize_repo()
                                commit_backup(f"批量初始备份 {stamp}", "")
                                did_local = True
                            else:
                                st = run_git("status", "--porcelain", check=False).stdout.strip()
                                if st:
                                    commit_backup(f"批量备份 {stamp}", "")
                                    did_local = True
                        if remote:
                            if not is_repo() or not get_current_head():
                                raise GitError("尚未创建任何本地版本")
                            for platform, label, owner, host in targets:
                                token = config[platform]["token"]
                                if rsub:
                                    push_project_subdir_to_remote(
                                        platform,
                                        token,
                                        rsub,
                                        private=True,
                                        repo_name=rname,
                                        owner=owner,
                                        host=host,
                                    )
                                else:
                                    push_project_to_remote(
                                        platform,
                                        token,
                                        private=True,
                                        repo_name=rname,
                                        owner=owner,
                                        host=host,
                                    )
                            head = get_current_head()
                            update_registry_project_sync(
                                path,
                                head=head,
                                synced_at=datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                                result="远端成功",
                                error="",
                            )
                            record_audit(mode_label, "success", project=name, target_repo=target_disp, detail=f"HEAD={head[:12]}")
                            ok_list.append(name)
                        else:
                            if did_local:
                                update_registry_project_sync(path, result="本地已备份", error="")
                                record_audit(mode_label, "success", project=name, detail="已创建增量版本")
                                ok_list.append(name)
                            else:
                                update_registry_project_sync(path, result="无变更跳过", error="")
                                skip_list.append(name)
                    except Exception as exc:
                        err = _scrub_secrets(str(exc))
                        update_registry_project_sync(path, result="失败", error=err)
                        record_audit(mode_label, "failed", project=name, target_repo=rname, detail=err)
                        fail_list.append(f"{name}：{err}")
            finally:
                set_active_project(previous_root)
            return ok_list, skip_list, fail_list

        def success(result):
            ok_list, skip_list, fail_list = result
            self._set_busy(False, f"{mode_label}完成：成功 {len(ok_list)}，跳过 {len(skip_list)}，失败 {len(fail_list)}")
            msg = [
                f"成功：{len(ok_list)} 个",
                f"跳过（无变更）：{len(skip_list)} 个",
                f"失败：{len(fail_list)} 个",
            ]
            if fail_list:
                msg.append("\n失败明细：\n" + "\n".join("· " + f for f in fail_list[:15]))
            messagebox.showinfo(f"{mode_label}汇总", "\n".join(msg))
            self._refresh_batch_overview()
            if self.current_project is not None:
                self.after(0, lambda: self.refresh())

        self._run_worker(
            task,
            success,
            f"{mode_label}失败",
            f"正在执行{mode_label}（共 {len(selected_entries)} 个工程），请稍候...",
        )

    def _check_background_clone_results(self):
        jobs_dir = APP_DIR / "clone_jobs"
        if not jobs_dir.is_dir():
            return
        messages = []
        for result_path in sorted(jobs_dir.glob("*.result.json")):
            try:
                result = json.loads(result_path.read_text(encoding="utf-8"))
            except Exception as exc:
                messages.append(f"读取后台克隆结果失败：{exc}")
            else:
                action = result.get("action") or "clone"
                action_label = {
                    "share": "分享仓库",
                    "update": "更新仓库",
                }.get(action, "克隆")
                if result.get("success"):
                    messages.append(
                        f"后台{action_label}完成：{result.get('source_name', '')} -> "
                        f"{result.get('target_name', '')}\n{result.get('url', '')}"
                    )
                else:
                    messages.append(
                        f"后台{action_label}失败：{result.get('source_name', '')} -> "
                        f"{result.get('target_name', '')}\n{result.get('error', '')}"
                    )
            try:
                result_path.unlink()
            except OSError:
                pass
        if messages:
            messagebox.showinfo("后台任务结果", "\n\n".join(messages))

    def _start_clone_job(self, task):
        action = task.get("action") or "clone"
        action_title = {
            "share": "正在分享仓库",
            "update": "正在更新仓库",
        }.get(action, "正在克隆远端仓库")
        action_text = {
            "share": "正在分享仓库",
            "update": "正在更新仓库",
        }.get(action, "正在克隆仓库")
        error_title = {
            "share": "分享仓库失败",
            "update": "更新仓库失败",
        }.get(action, "克隆仓库失败")
        try:
            process, _task_path, result_path = launch_clone_worker(task)
        except Exception as exc:
            log_error("启动后台任务失败", exc)
            messagebox.showerror("启动任务失败", str(exc))
            return
        style = ttk.Style(self)
        style.configure(
            "Green.Horizontal.TProgressbar",
            background="#28a745",
            troughcolor="#e8f5e9",
            bordercolor="#28a745",
            lightcolor="#4caf50",
            darkcolor="#1b5e20",
        )
        window = tk.Toplevel(self)
        window.title(action_title)
        window.transient(self)
        window.resizable(False, False)
        frame = ttk.Frame(window, padding=18)
        frame.pack(fill="both", expand=True)
        source_label = f"{task.get('source_owner', '')}/{task.get('source_name', '')}"
        target_label = task.get("target_name", "")
        ttk.Label(
            frame,
            text=f"{action_text}：{source_label} → {target_label}",
            font=("Microsoft YaHei UI", 10, "bold"),
        ).pack(anchor="w")
        ttk.Label(
            frame,
            text="任务已提交到独立后台进程，正在同步仓库内容...\n"
                 "可以关闭主程序，不会影响正在进行的任务；"
                 "完成后结果会写入日志，并在下次启动时提示。",
            foreground=HINT_COLOR,
            font=HINT_FONT,
            justify="left",
            wraplength=420,
        ).pack(anchor="w", pady=(6, 10))
        progress = ttk.Progressbar(
            frame,
            mode="indeterminate",
            style="Green.Horizontal.TProgressbar",
            length=420,
        )
        progress.pack(fill="x", pady=(0, 10))
        progress.start(12)
        ttk.Button(
            frame,
            text="关闭提示（后台继续）",
            command=window.destroy,
        ).pack(anchor="e")
        window.update_idletasks()
        try:
            x = self.winfo_rootx() + (self.winfo_width() - window.winfo_width()) // 2
            y = self.winfo_rooty() + (self.winfo_height() - window.winfo_height()) // 2
            window.geometry(f"+{max(x, 0)}+{max(y, 0)}")
        except tk.TclError:
            pass
        try:
            window.lift()
            window.attributes("-topmost", True)
            window.focus_force()
        except tk.TclError:
            pass

        def clear_progress_topmost():
            try:
                if window.winfo_exists():
                    window.attributes("-topmost", False)
            except tk.TclError:
                pass

        window.after(600, clear_progress_topmost)
        finished = {"done": False}

        def poll():
            if finished["done"] or self._closing:
                return
            if result_path.is_file():
                finished["done"] = True
                progress.stop()
                try:
                    window.destroy()
                except tk.TclError:
                    pass
                try:
                    result = json.loads(result_path.read_text(encoding="utf-8"))
                except Exception as exc:
                    result = {"success": False, "error": f"读取克隆结果失败：{exc}"}
                try:
                    result_path.unlink()
                except OSError:
                    pass
                selection = None
                result_action = result.get("action") or action
                result_is_share = result_action == "share"
                result_is_update = result_action == "update"
                if result.get("success"):
                    if result_is_share:
                        messagebox.showinfo(
                            "分享仓库完成",
                            f"后台分享仓库已完成：\n{result.get('url', '')}\n\n"
                            "源仓库后续更新不会自动同步，需要再次点击“分享仓库”。",
                        )
                    elif result_is_update:
                        messagebox.showinfo(
                            "仓库更新完成",
                            f"后台仓库更新已完成：\n{result.get('url', '')}\n\n"
                            "已只同步发生变化的内容，目标仓库保持独立；"
                            "后续更新需再次点击“更新仓库”。",
                        )
                    else:
                        messagebox.showinfo(
                            "克隆仓库完成",
                            f"后台克隆仓库已完成：\n{result.get('url', '')}\n\n"
                            "克隆仓库是独立副本，之后源仓库更新不会影响它。",
                        )
                    selection = {
                        "platform": result.get("platform") or task.get("platform"),
                        "scope": result.get("target_scope")
                        or task.get("target_scope")
                        or "personal",
                        "owner": result.get("target_owner", ""),
                        "name": result.get("target_name")
                        or task.get("target_name", ""),
                    }
                else:
                    result_error_title = {
                        "share": "分享仓库失败",
                        "update": "更新仓库失败",
                    }.get(result_action, "克隆仓库失败")
                    messagebox.showerror(
                        result_error_title,
                        result.get("error") or "未知错误",
                    )
                if not self._closing:
                    self.after(
                        0,
                        lambda selection=selection: self._manage_remote_repos(
                            initial_selection=selection
                        ),
                    )
                return
            if process.poll() is not None and process.returncode != 0:
                finished["done"] = True
                progress.stop()
                try:
                    window.destroy()
                except tk.TclError:
                    pass
                if not self._closing:
                    messagebox.showerror(
                        error_title,
                        f"后台任务异常退出（退出码 {process.returncode}）。\n"
                        f"请查看错误日志：{LOG_PATH}",
                    )
                return
            if not self._closing:
                self.after(400, poll)

        self.after(400, poll)

    def _manage_remote_repos(self, initial_selection=None):
        if self.busy:
            return
        config = load_remote_config()
        platforms = [
            platform
            for platform in PLATFORM_SPECS
            if str((config.get(platform) or {}).get("token") or "").strip()
        ]
        if not platforms:
            messagebox.showwarning(
                "未配置远端", "请先点击“远端设置...”填写 Gitee 或 GitHub 令牌。"
            )
            return

        pending_selection = dict(initial_selection) if initial_selection else {}
        dialog = tk.Toplevel(self)
        dialog.title("远端仓库管理")
        dialog.transient(self)
        dialog.resizable(True, True)
        dialog.minsize(960, 460)
        frame = ttk.Frame(dialog, padding=16)
        frame.pack(fill="both", expand=True)

        default_platform = platforms[0]
        if pending_selection.get("platform") in platforms:
            default_platform = pending_selection["platform"]
        platform_var = tk.StringVar(value=PLATFORM_SPECS[default_platform]["label"])
        scope_var = tk.StringVar()
        ttk.Label(frame, text="平台").grid(
            row=0, column=0, sticky="w", padx=(0, 6), pady=4
        )
        platform_combo = ttk.Combobox(
            frame,
            textvariable=platform_var,
            values=[PLATFORM_SPECS[p]["label"] for p in platforms],
            state="readonly",
            width=20,
        )
        platform_combo.grid(row=0, column=1, sticky="w", pady=4)
        ttk.Label(frame, text="空间").grid(
            row=0, column=2, sticky="w", padx=(12, 6), pady=4
        )
        scope_combo = ttk.Combobox(
            frame,
            textvariable=scope_var,
            state="readonly",
            width=24,
        )
        scope_combo.grid(row=0, column=3, sticky="ew", pady=4)
        frame.columnconfigure(3, weight=1)

        tree_frame = ttk.Frame(frame)
        tree_frame.grid(row=1, column=0, columnspan=4, sticky="nsew", pady=(8, 0))
        frame.rowconfigure(1, weight=1)
        tree = ttk.Treeview(
            tree_frame,
            columns=("name", "owner", "visibility", "size", "updated"),
            show="headings",
            height=12,
            selectmode="browse",
        )
        tree.heading("name", text="仓库名")
        tree.heading("owner", text="所属空间")
        tree.heading("visibility", text="可见性")
        tree.heading("size", text="大小")
        tree.heading("updated", text="最近更新")
        tree.column("name", width=180, anchor="w")
        tree.column("owner", width=170, anchor="w")
        tree.column("visibility", width=70, anchor="center")
        tree.column("size", width=100, anchor="e")
        tree.column("updated", width=150, anchor="center")
        scrollbar = ttk.Scrollbar(tree_frame, orient="vertical", command=tree.yview)
        tree.configure(yscrollcommand=scrollbar.set)
        tree.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")
        summary_label = ttk.Label(
            frame,
            text="总空间：--    已用空间：--",
            foreground=HINT_COLOR,
            font=HINT_FONT,
        )
        summary_label.grid(row=2, column=0, columnspan=4, sticky="w", pady=(8, 0))

        records = {}
        source_privacy_cache = {}
        size_cache = {}
        size_generation = {"value": 0}
        size_results = queue.Queue()
        update_repo_button = None
        scope_by_label = {}

        def platform_token(platform):
            return str((config.get(platform) or {}).get("token") or "").strip()

        def platform_scopes(platform):
            entry = config.get(platform) or {}
            if platform == "codeup":
                org_val = parse_codeup_org_value(entry.get("org_id"))
                label = f"组织空间 {org_val}" if org_val else "默认组织"
                return [("enterprise", label, org_val or None)]
            scopes = [("personal", "个人空间", None)]
            if platform == "gitee":
                enterprise_value = str(entry.get("enterprise") or "").strip()
                if enterprise_value:
                    try:
                        _host, enterprise_owner = parse_gitee_enterprise_target(
                            enterprise_value
                        )
                    except GitError:
                        enterprise_owner = enterprise_value.strip("/").split("/")[-1]
                    scopes.append(
                        (
                            "enterprise",
                            f"企业空间 {enterprise_value}",
                            enterprise_owner,
                        )
                    )
            return scopes

        def selected_platform_scope():
            platform = platform_by_label(platform_var.get())
            if platform is None:
                return None
            scope_key, owner = scope_by_label.get(scope_var.get(), ("personal", None))
            return platform, scope_key, owner

        def repo_size_cache_key(repo):
            return (
                repo.get("platform"),
                str(repo.get("owner") or "").lower(),
                str(repo.get("name") or "").lower(),
                str(repo.get("updated_at") or ""),
            )

        def update_space_summary():
            count = len(records)
            known = 0
            pending = 0
            total_bytes = 0
            for repo in records.values():
                key = repo_size_cache_key(repo)
                if key not in size_cache:
                    pending += 1
                    continue
                size_bytes = size_cache[key]
                if size_bytes is not None:
                    known += 1
                    total_bytes += size_bytes
            total_text = "统计中..." if pending else format_size(total_bytes)
            used_text = format_size(total_bytes) if (known or not pending) else "--"
            summary_label.configure(
                text=(
                    f"总空间（当前空间 {count} 个仓库合计）：{total_text}    "
                    f"已用空间：{used_text}（已统计 {known}/{count}）"
                )
            )

        def load_repo_sizes_worker(generation, repos):
            for repo in repos:
                key = repo_size_cache_key(repo)
                try:
                    size_bytes = remote_repo_size_bytes(
                        repo, platform_token(repo["platform"])
                    )
                except Exception:
                    size_bytes = None
                size_results.put((generation, key, size_bytes))

        def poll_repo_sizes():
            try:
                if not dialog.winfo_exists():
                    return
            except tk.TclError:
                return
            changed = False
            while True:
                try:
                    generation, key, size_bytes = size_results.get_nowait()
                except queue.Empty:
                    break
                if generation != size_generation["value"]:
                    continue
                size_cache[key] = size_bytes
                changed = True
                for iid, repo in records.items():
                    if repo_size_cache_key(repo) == key:
                        try:
                            tree.set(
                                iid,
                                "size",
                                "—" if size_bytes is None else format_size(size_bytes),
                            )
                        except tk.TclError:
                            return
            if changed:
                update_space_summary()
            try:
                dialog.after(120, poll_repo_sizes)
            except tk.TclError:
                pass

        def load_repos(_event=None):
            selection = selected_platform_scope()
            if selection is None:
                return
            platform, scope_key, owner = selection
            size_generation["value"] += 1
            generation = size_generation["value"]
            tree.delete(*tree.get_children())
            records.clear()
            source_privacy_cache.clear()
            refresh_update_repo_button()
            update_space_summary()
            try:
                repos = list_managed_repos(
                    platform,
                    platform_token(platform),
                    scope_key,
                    owner if scope_key == "enterprise" else None,
                )
            except GitError as exc:
                messagebox.showerror("读取仓库失败", str(exc), parent=dialog)
                return
            pending_repos = []
            for repo in repos:
                iid = f"{repo['owner']}/{repo['name']}"
                records[iid] = repo
                visibility = "私有" if repo["private"] else "公开"
                key = repo_size_cache_key(repo)
                if key not in size_cache:
                    if repo.get("size_bytes") is not None or repo.get("platform") == "github":
                        # GitHub 列表接口直接返回 size；无法获取时也记为已知，避免反复请求
                        size_cache[key] = repo.get("size_bytes")
                    elif repo.get("platform") == "gitee":
                        pending_repos.append(repo)
                if key in size_cache:
                    size_bytes = size_cache[key]
                    size_text = "—" if size_bytes is None else format_size(size_bytes)
                else:
                    size_text = "统计中..."
                tree.insert(
                    "",
                    "end",
                    iid=iid,
                    values=(
                        repo["name"],
                        repo["owner"],
                        visibility,
                        size_text,
                        format_repo_time(repo.get("updated_at")),
                    ),
                )
            update_space_summary()
            if pending_repos:
                threading.Thread(
                    target=load_repo_sizes_worker,
                    args=(generation, pending_repos),
                    daemon=True,
                ).start()

        def refresh_scope_choices(_event=None):
            platform = platform_by_label(platform_var.get())
            scopes = platform_scopes(platform)
            scope_by_label.clear()
            for key, text, owner in scopes:
                scope_by_label[text] = (key, owner)
            scope_combo.configure(values=[text for _key, text, _owner in scopes])
            selected_index = 0
            if pending_selection:
                wanted_scope = pending_selection.get("scope") or "personal"
                for index, (key, _text, _owner) in enumerate(scopes):
                    if key == wanted_scope:
                        selected_index = index
                        break
            scope_combo.current(selected_index)
            dialog.update_idletasks()
            load_repos()
            if pending_selection:
                iid = (
                    f"{pending_selection.get('owner', '')}/"
                    f"{pending_selection.get('name', '')}"
                )
                if tree.exists(iid):
                    tree.selection_set(iid)
                    tree.focus(iid)
                    tree.see(iid)
                    refresh_update_repo_button()
                pending_selection.clear()

        def selected_repo():
            selection = tree.selection()
            if not selection:
                messagebox.showwarning(
                    "未选择仓库", "请先在列表中选择一个仓库。", parent=dialog
                )
                return None
            return records.get(selection[0])

        def source_repo_is_private(source):
            platform = source["platform"]
            source_scope = source.get("source_scope") or "personal"
            source_owner = str(source.get("source_owner") or "")
            source_name = str(source.get("source_name") or "")
            cache_key = remote_repo_link_key(
                platform, source_scope, source_owner, source_name
            )
            if cache_key in source_privacy_cache:
                return source_privacy_cache[cache_key]
            for record in records.values():
                if (
                    record.get("platform") == platform
                    and (record.get("scope") or "personal") == source_scope
                    and str(record.get("owner") or "").lower()
                    == source_owner.lower()
                    and str(record.get("name") or "").lower()
                    == source_name.lower()
                ):
                    result = bool(record.get("private"))
                    source_privacy_cache[cache_key] = result
                    return result
            try:
                exists, is_public = get_remote_repo_public_state(
                    platform,
                    platform_token(platform),
                    source_owner,
                    source_name,
                )
            except Exception:
                return False
            result = bool(exists and not is_public)
            source_privacy_cache[cache_key] = result
            return result

        def refresh_update_repo_button(_event=None):
            if update_repo_button is None:
                return
            enabled = False
            selection = tree.selection()
            if selection:
                repo = records.get(selection[0])
                if repo is not None and not repo.get("private"):
                    source = resolve_remote_repo_source(repo)
                    if source is not None and source_repo_is_private(source):
                        enabled = True
            update_repo_button.configure(
                state="normal" if enabled else "disabled"
            )

        def add_repo():
            if not self._require_admin("创建远端仓库", parent=dialog):
                return
            selection = selected_platform_scope()
            if selection is None:
                return
            platform, scope_key, owner = selection
            scope_label = scope_var.get()
            add_dialog = tk.Toplevel(dialog)
            add_dialog.title("添加远端仓库")
            add_dialog.transient(dialog)
            add_dialog.resizable(False, False)
            add_frame = ttk.Frame(add_dialog, padding=16)
            add_frame.pack(fill="both", expand=True)
            ttk.Label(
                add_frame,
                text=f"平台：{PLATFORM_SPECS[platform]['label']}    空间：{scope_label}",
                foreground=HINT_COLOR,
                font=HINT_FONT,
            ).grid(row=0, column=0, columnspan=2, sticky="w", pady=(0, 8))
            ttk.Label(add_frame, text="仓库名").grid(
                row=1, column=0, sticky="w", padx=(0, 6), pady=4
            )
            name_var = tk.StringVar()
            name_entry = ttk.Entry(add_frame, textvariable=name_var, width=32)
            name_entry.grid(row=1, column=1, sticky="ew", pady=4)
            public_var = tk.BooleanVar(value=False)
            ttk.Checkbutton(
                add_frame, text="创建为公开仓库", variable=public_var
            ).grid(row=2, column=0, columnspan=2, sticky="w", pady=(4, 0))
            ttk.Label(
                add_frame,
                text="仓库名只能包含字母、数字、点、下划线、短横线。\n"
                     "空仓库可能无法直接设为公开，可先创建私有仓库并推送内容后再设为公开。",
                foreground=HINT_COLOR,
                font=HINT_FONT,
                wraplength=360,
                justify="left",
            ).grid(row=3, column=0, columnspan=2, sticky="w", pady=(8, 0))

            def confirm_add():
                name = name_var.get().strip()
                if not name:
                    messagebox.showwarning(
                        "仓库名不能为空", "请输入仓库名。", parent=add_dialog
                    )
                    return
                try:
                    create_managed_repo(
                        platform,
                        platform_token(platform),
                        scope_key,
                        owner if scope_key == "enterprise" else None,
                        name,
                        private=not public_var.get(),
                    )
                except GitError as exc:
                    messagebox.showerror("创建仓库失败", str(exc), parent=add_dialog)
                    return
                add_dialog.destroy()
                load_repos()
                messagebox.showinfo("创建完成", f"已创建仓库：{name}", parent=dialog)

            add_buttons = ttk.Frame(add_frame)
            add_buttons.grid(row=4, column=0, columnspan=2, sticky="e", pady=(12, 0))
            ttk.Button(add_buttons, text="取消", command=add_dialog.destroy).pack(side="right")
            ttk.Button(add_buttons, text="创建", command=confirm_add).pack(
                side="right", padx=(0, 8)
            )
            name_entry.focus_set()

        def clone_repo():
            if not self._require_admin("克隆远端仓库", parent=dialog):
                return
            repo = selected_repo()
            if repo is None:
                return
            platform = repo["platform"]
            source_scope = repo.get("scope") or "personal"
            scopes = platform_scopes(platform)
            scope_label_map = {text: (key, owner) for key, text, owner in scopes}
            source_scope_label = next(
                (text for key, text, _owner in scopes if key == source_scope),
                scopes[0][1],
            )

            clone_dialog = tk.Toplevel(dialog)
            clone_dialog.title("克隆远端仓库")
            clone_dialog.transient(dialog)
            clone_dialog.resizable(False, False)
            clone_frame = ttk.Frame(clone_dialog, padding=16)
            clone_frame.pack(fill="both", expand=True)
            visibility = "公开" if not repo["private"] else "私有"
            ttk.Label(
                clone_frame,
                text=f"源仓库：{repo['owner']}/{repo['name']}（{visibility}）",
                foreground=HINT_COLOR,
                font=HINT_FONT,
            ).grid(row=0, column=0, columnspan=2, sticky="w", pady=(0, 8))

            ttk.Label(clone_frame, text="目标空间").grid(
                row=1, column=0, sticky="w", padx=(0, 6), pady=4
            )
            clone_scope_var = tk.StringVar(value=source_scope_label)
            clone_scope_combo = ttk.Combobox(
                clone_frame,
                textvariable=clone_scope_var,
                values=[text for _key, text, _owner in scopes],
                state="readonly",
                width=30,
            )
            clone_scope_combo.grid(row=1, column=1, sticky="ew", pady=4)

            ttk.Label(clone_frame, text="新仓库名").grid(
                row=2, column=0, sticky="w", padx=(0, 6), pady=4
            )
            clone_name_var = tk.StringVar(value=f"{repo['name']}-clone")
            clone_name_entry = ttk.Entry(
                clone_frame, textvariable=clone_name_var, width=32
            )
            clone_name_entry.grid(row=2, column=1, sticky="ew", pady=4)

            clone_public_var = tk.BooleanVar(value=False)
            ttk.Checkbutton(
                clone_frame, text="克隆完成后设为公开仓库", variable=clone_public_var
            ).grid(row=3, column=0, columnspan=2, sticky="w", pady=(4, 0))
            ttk.Label(
                clone_frame,
                text="克隆得到的是独立仓库：之后源仓库的新提交不会自动同步到克隆仓库。",
                foreground=HINT_COLOR,
                font=HINT_FONT,
                wraplength=380,
                justify="left",
            ).grid(row=4, column=0, columnspan=2, sticky="w", pady=(8, 0))

            def confirm_clone():
                new_name = clone_name_var.get().strip()
                if not new_name:
                    messagebox.showwarning(
                        "仓库名不能为空", "请输入新仓库名。", parent=clone_dialog
                    )
                    return
                if not re.fullmatch(r"[A-Za-z0-9._-]+", new_name):
                    messagebox.showwarning(
                        "仓库名无效",
                        "仓库名只能包含字母、数字、点、下划线、短横线。",
                        parent=clone_dialog,
                    )
                    return
                target_scope_key, target_enterprise = scope_label_map.get(
                    clone_scope_var.get(), ("personal", None)
                )
                if target_scope_key == source_scope and new_name == repo["name"]:
                    messagebox.showwarning(
                        "仓库名冲突",
                        "新仓库名不能与源仓库相同，请换一个名字。",
                        parent=clone_dialog,
                    )
                    return
                task = {
                    "platform": platform,
                    "source_owner": repo["owner"],
                    "source_name": repo["name"],
                    "source_scope": source_scope,
                    "target_scope": target_scope_key,
                    "target_enterprise": target_enterprise,
                    "target_name": new_name,
                    "make_public": bool(clone_public_var.get()),
                }
                clone_dialog.destroy()
                dialog.destroy()
                self._start_clone_job(task)

            clone_buttons = ttk.Frame(clone_frame)
            clone_buttons.grid(
                row=5, column=0, columnspan=2, sticky="e", pady=(12, 0)
            )
            ttk.Button(
                clone_buttons, text="取消", command=clone_dialog.destroy
            ).pack(side="right")
            ttk.Button(
                clone_buttons, text="开始克隆", command=confirm_clone
            ).pack(side="right", padx=(0, 8))
            clone_name_entry.focus_set()

        def share_repo():
            if not self._require_admin("分享远端仓库", parent=dialog):
                return
            repo = selected_repo()
            if repo is None:
                return
            platform = repo["platform"]
            spec = PLATFORM_SPECS[platform]
            if not repo["private"]:
                url = f"https://{spec['host']}/{repo['owner']}/{repo['name']}"
                try:
                    self.clipboard_clear()
                    self.clipboard_append(url)
                except tk.TclError:
                    pass
                messagebox.showinfo(
                    "分享仓库地址",
                    f"仓库“{repo['owner']}/{repo['name']}”本身已经是公开仓库，可直接分享：\n"
                    f"{url}\n\n地址已复制到剪贴板。",
                    parent=dialog,
                )
                return

            source_scope = repo.get("scope") or "personal"
            share_name = build_share_repo_name(repo["name"])
            confirm = messagebox.askyesno(
                "确认分享仓库",
                f"源仓库：{repo['owner']}/{repo['name']}（私有）\n"
                f"将创建/更新公开分享仓库：{repo['owner']}/{share_name}\n\n"
                "分享仓库是独立副本，源仓库后续更新不会自动同步；"
                "需要再次点击“分享仓库”才会更新分享仓库。\n"
                "是否继续？",
                parent=dialog,
            )
            if not confirm:
                return
            task = {
                "action": "share",
                "platform": platform,
                "source_owner": repo["owner"],
                "source_name": repo["name"],
                "source_scope": source_scope,
                "target_scope": source_scope,
                "target_enterprise": repo["owner"]
                if source_scope == "enterprise"
                else None,
                "target_name": share_name,
                "make_public": True,
            }
            dialog.destroy()
            self._start_clone_job(task)

        def update_repo():
            if not self._require_admin("更新分享仓库", parent=dialog):
                return
            repo = selected_repo()
            if repo is None:
                return
            if repo["private"]:
                messagebox.showinfo(
                    "无法更新仓库",
                    "选中的仓库是私有仓库；只有公开的克隆仓库或分享仓库可以更新。",
                    parent=dialog,
                )
                return
            source = resolve_remote_repo_source(repo)
            if source is None:
                messagebox.showwarning(
                    "无法识别源仓库",
                    f"仓库“{repo['owner']}/{repo['name']}”不是以 -clone 或 -share 结尾，"
                    "也没有保存过克隆/分享来源，无法确定要更新它的源仓库。\n\n"
                    "只有通过本工具克隆的仓库，或名称以 -clone / -share 结尾的仓库可以自动更新。",
                    parent=dialog,
                )
                return
            if not source_repo_is_private(source):
                messagebox.showwarning(
                    "找不到对应的私有仓库",
                    f"对应的源仓库“{source['source_owner']}/{source['source_name']}”"
                    "不存在或不是私有仓库，无法更新。",
                    parent=dialog,
                )
                return
            target_scope = repo.get("scope") or "personal"
            source_label = (
                f"{source['source_owner']}/{source['source_name']}"
            )
            target_label = f"{repo['owner']}/{repo['name']}"
            try:
                dialog.update_idletasks()
                dialog.lift()
                dialog.attributes("-topmost", True)
                dialog.focus_force()
            except tk.TclError:
                pass
            try:
                confirm = messagebox.askyesno(
                    "确认更新仓库",
                    f"源仓库：{source_label}\n"
                    f"目标仓库：{target_label}\n\n"
                    "将只同步源仓库发生变化的提交和分支，"
                    "目标仓库中源仓库没有的提交或分支会被覆盖。\n"
                    "是否确认更新？",
                    parent=dialog,
                    default=messagebox.NO,
                )
            finally:
                try:
                    dialog.attributes("-topmost", False)
                except tk.TclError:
                    pass
            if not confirm:
                return
            task = {
                "action": "update",
                "platform": repo["platform"],
                "source_owner": source["source_owner"],
                "source_name": source["source_name"],
                "source_scope": source["source_scope"],
                "target_scope": target_scope,
                "target_enterprise": repo["owner"]
                if target_scope == "enterprise"
                else None,
                "target_name": repo["name"],
                "make_public": not repo["private"],
            }
            dialog.destroy()
            try:
                self.lift()
            except tk.TclError:
                pass
            self._start_clone_job(task)

        def change_visibility(private):
            if not self._require_admin("修改仓库可见性", parent=dialog):
                return
            repo = selected_repo()
            if repo is None:
                return
            if repo["private"] == private:
                current = "私有" if private else "公开"
                messagebox.showinfo(
                    "无需修改",
                    f"仓库“{repo['name']}”已经是{current}仓库。",
                    parent=dialog,
                )
                return
            target = "私有" if private else "公开"
            if not private:
                if not self._confirm_dangerous_action(
                    "将私有仓库设为公开",
                    f"确定将仓库“{repo['owner']}/{repo['name']}”设为公开吗？\n"
                    "公开后互联网上任何人都能查看全部代码与历史版本，请确认不含敏感信息！",
                    "设为公开",
                    target_repo=f"{repo['owner']}/{repo['name']}",
                    require_password=True,
                    require_text="确认",
                    parent=dialog,
                ):
                    return
            else:
                confirm = messagebox.askyesno(
                    "确认修改可见性",
                    f"确定将仓库“{repo['owner']}/{repo['name']}”设为私有吗？",
                    parent=dialog,
                )
                if not confirm:
                    return
            try:
                set_managed_repo_visibility(
                    repo["platform"],
                    platform_token(repo["platform"]),
                    repo["owner"],
                    repo["name"],
                    private,
                )
            except GitError as exc:
                record_audit("修改仓库可见性", "failed", target_repo=f"{repo['owner']}/{repo['name']}", detail=str(exc))
                messagebox.showerror("修改可见性失败", str(exc), parent=dialog)
                return
            record_audit("修改仓库可见性", "success", target_repo=f"{repo['owner']}/{repo['name']}", detail=f"设为{target}")
            load_repos()
            messagebox.showinfo(
                "修改完成", f"仓库“{repo['name']}”已设为{target}。", parent=dialog
            )

        def delete_repo():
            if not self._require_admin("删除远端仓库", parent=dialog):
                return
            repo = selected_repo()
            if repo is None:
                return
            if not self._confirm_dangerous_action(
                "删除远端仓库",
                f"确定永久删除远端仓库“{repo['owner']}/{repo['name']}”吗？\n"
                "此操作会永久删除远端仓库及所有历史内容！",
                "删除远端仓库",
                target_repo=f"{repo['owner']}/{repo['name']}",
                require_password=True,
                require_text="确认",
                parent=dialog,
            ):
                return
            try:
                delete_managed_repo(
                    repo["platform"],
                    platform_token(repo["platform"]),
                    repo["owner"],
                    repo["name"],
                )
            except GitError as exc:
                record_audit("删除远端仓库", "failed", target_repo=f"{repo['owner']}/{repo['name']}", detail=str(exc))
                messagebox.showerror("删除仓库失败", str(exc), parent=dialog)
                return
            record_audit("删除远端仓库", "success", target_repo=f"{repo['owner']}/{repo['name']}", detail="已永久删除")
            load_repos()
            messagebox.showinfo("删除完成", f"已删除远端仓库：{repo['name']}", parent=dialog)

        buttons = ttk.Frame(frame)
        buttons.grid(row=3, column=0, columnspan=4, sticky="ew", pady=(10, 0))
        ttk.Button(buttons, text="刷新列表", command=load_repos).pack(side="left")
        ttk.Button(buttons, text="添加仓库...", command=add_repo).pack(
            side="left", padx=(8, 0)
        )
        ttk.Button(buttons, text="克隆仓库...", command=clone_repo).pack(
            side="left", padx=(8, 0)
        )
        update_repo_button = ttk.Button(
            buttons, text="更新仓库", command=update_repo, state="disabled"
        )
        update_repo_button.pack(side="left", padx=(8, 0))
        ttk.Button(buttons, text="分享仓库", command=share_repo).pack(
            side="left", padx=(8, 0)
        )
        ttk.Button(
            buttons, text="设为公开", command=lambda: change_visibility(False)
        ).pack(side="left", padx=(8, 0))
        ttk.Button(
            buttons, text="设为私有", command=lambda: change_visibility(True)
        ).pack(side="left", padx=(8, 0))
        ttk.Button(buttons, text="删除仓库", command=delete_repo).pack(
            side="left", padx=(8, 0)
        )
        ttk.Button(buttons, text="关闭", command=dialog.destroy).pack(side="right")

        platform_combo.bind("<<ComboboxSelected>>", refresh_scope_choices)
        scope_combo.bind("<<ComboboxSelected>>", load_repos)
        tree.bind("<<TreeviewSelect>>", refresh_update_repo_button)
        refresh_scope_choices()
        dialog.after(120, poll_repo_sizes)

    def _set_busy(self, busy, message=None):
        self.busy = busy
        self.project_combo.configure(state="disabled" if busy else "readonly")
        button_state = "disabled" if busy else "normal"
        for button in (
            self.refresh_button,
            self.choose_button,
            self.remote_manage_button,
            self.create_button,
            self.restore_button,
            self.delete_button,
            self.delete_all_button,
            self.remote_config_button,
            self.remote_push_button,
            self.remote_pull_button,
            self.remote_resume_button,
            self.public_download_button,
            self.role_action_button,
            self.security_button,
            self.batch_refresh_button,
            self.batch_add_button,
            self.batch_scan_button,
            self.batch_edit_button,
            self.batch_remove_button,
            self.batch_local_button,
            self.batch_remote_button,
            self.batch_all_backup_button,
        ):
            button.configure(state=button_state)
        self.remote_stop_button.configure(state="normal" if busy else "disabled")
        if not busy:
            self._apply_role_button_states()
        if busy:
            self.progress_bar.start(12)
        else:
            self.progress_bar.stop()
            self.progress_bar.configure(mode="indeterminate")
            self.progress_bar.configure(value=0)
        if message is not None:
            self.progress.configure(text=message)
        self.update_idletasks()

    def _update_download_progress(self, progress):
        # 下载回调来自后台线程，只入队，由主线程定时取出更新界面，避免跨线程操作 Tk 控件
        self.download_progress_queue.put(progress)

    def _drain_download_progress(self):
        if self._closing:
            return
        self._apply_queued_download_progress()
        self.after(50, self._drain_download_progress)

    def _apply_queued_download_progress(self):
        while True:
            try:
                progress = self.download_progress_queue.get_nowait()
            except queue.Empty:
                break
            self._apply_download_progress(progress)

    def _apply_download_progress(self, progress):
        if not self.busy:
            return
        is_upload = (progress.get("direction") or "download") == "upload"
        percent = progress.get("percent")
        phase = progress.get("phase") or ("正在上传文件" if is_upload else "正在下载文件")
        repo = progress.get("repo") or ""
        size = progress.get("size") or ""
        speed = progress.get("speed") or ""
        count = progress.get("count") or ""
        downloaded_size = progress.get("downloaded_size") or ""
        files = progress.get("files") or []

        if percent is not None:
            self.progress_bar.configure(mode="determinate", maximum=100)
            next_percent = max(0, min(100, percent))
            if next_percent != 0 or self.last_download_percent is None:
                if self.last_download_percent is None or next_percent >= self.last_download_percent:
                    self.last_download_percent = next_percent
                    self.progress_bar.configure(value=next_percent)
        if size or downloaded_size:
            candidate_size = size or downloaded_size
            if candidate_size and candidate_size not in ("0 B", "0 b"):
                candidate_bytes = parse_size_bytes(candidate_size)
                if candidate_bytes is not None:
                    if self.last_download_size_bytes is None or candidate_bytes >= self.last_download_size_bytes:
                        self.last_download_size_bytes = candidate_bytes
                        self.last_download_size = format_size(candidate_bytes)
        if speed:
            candidate_speed = parse_speed_bytes(speed)
            if candidate_speed is not None:
                if self.last_download_speed_bytes is None:
                    self.last_download_speed_bytes = candidate_speed
                else:
                    self.last_download_speed_bytes = (
                        self.last_download_speed_bytes * 0.7
                        + candidate_speed * 0.3
                    )
                self.last_download_speed = format_speed_bytes(self.last_download_speed_bytes)

        percent_text = (
            f"{self.last_download_percent}%"
            if self.last_download_percent is not None
            else "--"
        )
        size_text = self.last_download_size or "--"
        speed_text = self.last_download_speed or "--"
        size_prefix = "已上传" if is_upload else "已下载"
        self.download_percent_label.configure(text=f"百分比：{percent_text}")
        self.download_size_label.configure(text=f"{size_prefix}：{size_text}")
        self.download_speed_label.configure(text=f"速率：{speed_text}")
        eta = progress.get("eta")
        if eta:
            self.download_eta_label.configure(text=f"剩余时间：{eta}")
        if files:
            self.download_file_label.configure(
                text="最近落盘文件：" + "、".join(files[:3])
            )
        elif count:
            if is_upload:
                prefix = "上传对象："
            else:
                prefix = "写入文件：" if "写入" in phase else "下载对象："
            self.download_file_label.configure(text=f"{prefix}{count}")
        else:
            stage_prefix = "上传阶段：" if is_upload else "下载阶段："
            self.download_file_label.configure(text=f"{stage_prefix}{phase}")

        action_text = f"正在备份到远端：{repo}" if is_upload else f"正在下载：{repo}"
        text_parts = [action_text, phase]
        self.progress.configure(text="  |  ".join(text_parts))

    def _run_worker(
        self,
        function,
        success,
        error_message,
        busy_message="正在执行 Git 操作，请稍候...",
        failure=None,
    ):
        if self.busy:
            return
        self.worker_generation += 1
        generation = self.worker_generation

        def worker():
            try:
                result = function()
            except Exception as exc:
                self.worker_results.put(("error", generation, error_message, exc, failure))
            else:
                self.worker_results.put(("success", generation, success, result, error_message))

        self._set_busy(True, busy_message)
        threading.Thread(target=worker, daemon=True).start()
        self.after(30, self._poll_worker)

    def _poll_worker(self):
        if self._closing:
            return
        try:
            outcome = self.worker_results.get_nowait()
        except queue.Empty:
            self.after(30, self._poll_worker)
            return

        if outcome[1] != self.worker_generation:
            self.after(30, self._poll_worker)
            return

        if outcome[0] == "error":
            _, _generation, error_message, error, failure = outcome
            self._handle_worker_error(error_message, error)
            if failure is not None:
                try:
                    failure()
                except Exception as exc:
                    log_error("恢复下载前的工程选择失败", exc)
            return

        _, _generation, success, result, error_message = outcome
        try:
            success(result)
        except Exception as exc:
            self._handle_worker_error("操作完成，但界面刷新失败", exc)
        finally:
            self._set_busy(False)

    def _handle_worker_error(self, error_message, error):
        if isinstance(error, DownloadStoppedError):
            self._set_busy(False, str(error))
            self.download_percent_label.configure(text="百分比：已停止")
            self.download_speed_label.configure(text="速率：已停止")
            self.download_eta_label.configure(text="剩余时间：已停止")
            return
        if isinstance(error, RemoteConflictError):
            log_event(f"{error_message}：{error}")
            self._clear_download_progress()
            self._set_busy(False, f"已拦截覆盖：{error_message}")
            want_force = messagebox.askyesno(
                "检测到远端冲突（已拦截）",
                f"{error}\n\n"
                "推荐点击“否”，先从远端下载最新版本。\n"
                "若确认需要以本地版本强行覆盖远端，请点击“是”（需高危二次确认）。",
            )
            if want_force and self.current_project is not None:
                if self._require_admin("强制覆盖远端") and self._confirm_dangerous_action(
                    "强制覆盖远端仓库",
                    f"即将用本地工程“{self.current_project.name}”强行覆盖远端 main 分支！\n"
                    "远端上其他成员提交的新版本将被丢弃，无法通过界面撤销。",
                    "强制覆盖远端",
                    project=self.current_project.name,
                    require_password=True,
                    require_text="确认",
                ):
                    self.after(0, lambda: self._push_remote(force_push=True))
            return
        log_error(error_message, error)
        messagebox.showerror(error_message, f"{error}\n\n错误日志：{LOG_PATH}")
        self._set_busy(False, f"{error_message}：{error}")

    def _show_downloading_project(self, target_dir):
        # 开始下载时先把“当前工程”切到目标工程，下载完成后载入其版本列表
        self.project_var.set(target_dir.name)
        self.title(format_app_title(f"{target_dir.name}（正在下载）"))
        self.versions = []
        self.selected_commit = None
        for item in self.tree.get_children():
            self.tree.delete(item)
        self._set_text(self.status, "正在下载远端工程，完成后自动载入版本列表。")
        self._show_empty_detail()

    def _restore_project_after_download(self, message):
        self._clear_download_progress()
        previous = self._download_previous_project
        self._download_previous_project = None
        if previous is not None and previous.is_dir():
            self._activate_project(previous)
        elif self.current_project is None:
            self.project_var.set("")
            self.title(format_app_title("请选择备份工程"))
        self.progress.configure(text=message)

    def _on_close(self):
        self._closing = True
        process = ACTIVE_DOWNLOAD
        if process:
            if DOWNLOAD_CANCEL_EVENT is not None:
                DOWNLOAD_CANCEL_EVENT.set()
            terminate_active_download(process)
            log_event("关闭程序时停止了正在进行的下载")
        self.destroy()

    def refresh(self, completion_message=None):
        if self.busy or self.current_project is None:
            return

        def load():
            return get_versions(), get_status()

        def success(data):
            versions, status = data
            self.versions = versions
            for item in self.tree.get_children():
                self.tree.delete(item)
            for index, version in enumerate(versions):
                date = version["date"][:19].replace("T", " ")
                self.tree.insert(
                    "",
                    "end",
                    iid=str(index),
                    values=(date, version["subject"], version["status"]),
                )
            self._set_text(self.status, status)
            self._show_empty_detail()
            self.selected_commit = None
            self.progress.configure(
                text=completion_message or f"当前工程：{self.current_project.name}，共 {len(versions)} 个版本"
            )

        self._run_worker(
            load,
            success,
            "刷新失败",
            "正在刷新版本列表，请稍候...",
        )

    def _on_select(self, _event):
        selection = self.tree.selection()
        if not selection:
            return
        index = int(selection[0])
        version = self.versions[index]
        self.selected_commit = version["commit"]
        body = version["body"] or "未填写技术状态说明"
        date = version["date"][:19].replace("T", " ")
        self._set_text(
            self.detail,
            f"提交：{version['commit']}\n"
            f"日期：{date}\n"
            f"备份说明：{version['subject']}\n"
            f"{body}",
        )

    def _show_empty_detail(self):
        self._set_text(self.detail, "请选择一个版本查看详细说明。")

    def _create_backup(self):
        if self.busy:
            return
        if self.current_project is None:
            messagebox.showwarning("未选择工程", "请先点击“选择备份工程...”选择要备份的工程。")
            return
        project_name = self.current_project.name
        description = self.description.get().strip()
        if not description:
            description = f"工程备份 {datetime.now().strftime('%Y-%m-%d %H:%M:%S')}"
        status_info = self.status_info.get("1.0", "end").strip()

        def success(commit):
            record_audit("创建本地备份", "success", project=project_name, detail=f"commit={commit[:12]} {description}")
            update_registry_project_sync(self.current_project, result="本地已备份", error="")
            self._set_busy(False, f"备份完成（{project_name}）：{commit[:12]}")
            messagebox.showinfo(
                "备份完成",
                f"已在工程“{project_name}”创建版本：{commit[:12]}",
            )
            self.description.delete(0, "end")
            self.status_info.delete("1.0", "end")
            self.after(
                0, lambda: self.refresh(f"备份完成（{project_name}）：{commit[:12]}")
            )
            self.after(0, self._refresh_batch_overview)

        self._run_worker(
            lambda: commit_backup(description, status_info),
            success,
            f"创建备份失败（{project_name}）",
            f"正在创建备份（{project_name}），请稍候...",
        )

    def _restore_selected(self):
        if self.busy:
            return
        if self.current_project is None:
            messagebox.showwarning("未选择工程", "请先点击“选择备份工程...”选择要备份的工程。")
            return
        if not self.selected_commit:
            messagebox.showwarning("未选择版本", "请先在版本目录中选择要恢复的版本。")
            return
        selected = self.versions[int(self.tree.selection()[0])]
        project_name = self.current_project.name
        confirm = messagebox.askyesno(
            "确认恢复",
            f"确定将工程“{project_name}”恢复到以下版本吗？\n\n"
            f"日期：{selected['date'][:19].replace('T', ' ')}\n"
            f"说明：{selected['subject']}\n\n"
            "恢复前会自动创建安全备份分支。",
        )
        if not confirm:
            return

        def success(branch):
            self._set_busy(False, f"恢复完成（{project_name}）：{self.selected_commit[:12]}")
            messagebox.showinfo(
                "恢复完成",
                f"工程“{project_name}”已恢复到版本：{self.selected_commit[:12]}\n"
                f"恢复前的工程已保存在分支：{branch}",
            )
            self.after(
                0, lambda: self.refresh(f"恢复完成（{project_name}）：{branch}")
            )

        self._run_worker(
            lambda: restore_commit(self.selected_commit),
            success,
            f"恢复失败（{project_name}）",
            f"正在恢复版本（{project_name}），请稍候...",
        )

    def _delete_all_local_versions(self):
        if self.busy:
            return
        if not self._require_admin("删除全部本地备份"):
            return
        if self.current_project is None:
            messagebox.showwarning("未选择工程", "请先点击“选择备份工程...”选择要备份的工程。")
            return

        project_name = self.current_project.name
        if not self._confirm_dangerous_action(
            "删除全部本地备份",
            f"确定删除工程“{project_name}”的全部本地备份吗？\n"
            "此操作会删除所有本地版本和安全分支并清除本地 Git 元数据（工程文件保留，远端仓库不受影响）。",
            "删除全部本地备份",
            project=project_name,
            require_password=True,
            require_text="确认",
        ):
            return

        def success(ref_count):
            record_audit("删除全部本地备份", "success", project=project_name, detail=f"清理引用数={ref_count}")
            self._set_busy(False, f"全部本地备份已删除（{project_name}）")
            messagebox.showinfo(
                "删除完成",
                f"已删除工程“{project_name}”的全部本地备份并清除本地 Git 仓库信息。\n"
                "工程文件已保留，远端仓库未受影响。",
            )
            self.after(0, lambda: self.refresh("全部本地备份已删除"))
            self.after(0, self._refresh_batch_overview)

        self._run_worker(
            delete_all_local_versions,
            success,
            f"删除全部本地备份失败（{project_name}）",
            f"正在删除全部本地备份（{project_name}），请稍候...",
        )

    def _delete_selected(self):
        if self.busy:
            return
        if not self._require_admin("删除单个版本"):
            return
        if self.current_project is None:
            messagebox.showwarning("未选择工程", "请先点击“选择备份工程...”选择要备份的工程。")
            return
        if not self.selected_commit:
            messagebox.showwarning("未选择版本", "请先在版本目录中选择要删除的版本。")
            return
        selected = self.versions[int(self.tree.selection()[0])]
        commit = self.selected_commit
        project_name = self.current_project.name
        if not self._confirm_dangerous_action(
            "删除选中的版本",
            f"确定从工程“{project_name}”的历史中删除以下版本吗？\n\n"
            f"日期：{selected['date'][:19].replace('T', ' ')}\n"
            f"说明：{selected['subject']}\n\n"
            "删除后将重写后续版本历史（当前工作区文件保留）。",
            "删除单个版本",
            project=project_name,
            require_password=True,
            require_text="确认",
        ):
            return

        def success(new_head):
            record_audit("删除单个版本", "success", project=project_name, detail=f"删除={commit[:12]}")
            self._set_busy(False, f"版本已删除（{project_name}）：{commit[:12]}")
            latest_text = "已无版本记录，本地 Git 仓库信息已清除，工程文件已保留" if new_head is None else f"当前最新版本：{new_head[:12]}"
            messagebox.showinfo(
                "删除完成",
                f"已从工程“{project_name}”删除版本：{commit[:12]}\n"
                f"{latest_text}",
            )
            self.after(
                0, lambda: self.refresh(f"版本已删除（{project_name}）：{commit[:12]}")
            )
            self.after(0, self._refresh_batch_overview)

        self._run_worker(
            lambda: delete_version(commit),
            success,
            f"删除版本失败（{project_name}）",
            f"正在删除版本（{project_name}），请稍候...",
        )

    def _update_remote_status(self):
        parts = []
        config = load_remote_config()
        for platform, spec in PLATFORM_SPECS.items():
            entry = config.get(platform) or {}
            enabled = bool(entry.get("enabled") and entry.get("token"))
            detail = f"{spec['label']}：{'已配置' if enabled else '未配置'}"
            if platform == "gitee":
                enterprise = str(entry.get("enterprise") or "").strip()
                if enterprise:
                    detail += f"（企业空间：{enterprise}）"
                if enabled:
                    selected = []
                    if entry.get("backup_personal"):
                        selected.append("个人")
                    if entry.get("backup_enterprise") and enterprise:
                        selected.append("企业空间")
                    detail += "；备份目标：" + ("、".join(selected) if selected else "未勾选")
            elif platform == "codeup":
                if enabled:
                    org_val = parse_codeup_org_value(entry.get("org_id"))
                    if org_val:
                        detail += f"（组织：{org_val}）"
                    detail += "；备份：" + ("是" if entry.get("backup") else "否")
            elif enabled:
                gh_owner = parse_github_owner_value(entry.get("owner"))
                if gh_owner:
                    detail += f"（目标：{gh_owner}）"
                detail += "；备份目标：" + ("已勾选" if entry.get("backup") else "未勾选")
            parts.append(detail)
        self.remote_status.configure(
            text="远端：" + "    ".join(parts) + f"\n存储：{remote_storage_mode_label()}"
        )

    def _configure_remote(self):
        if self.busy:
            return
        if not self._require_admin("修改远端令牌配置"):
            return
        config = load_remote_config()
        gitee = config.get("gitee") or {}
        github = config.get("github") or {}
        codeup = config.get("codeup") or {}

        dialog = tk.Toplevel(self)
        dialog.title("远端设置")
        dialog.transient(self)
        dialog.grab_set()
        dialog.resizable(False, False)
        frame = ttk.Frame(dialog, padding=16)
        frame.pack(fill="both", expand=True)

        row = 0
        ttk.Label(frame, text="Gitee（码云）", style="Section.TLabelframe.Label").grid(
            row=row, column=0, columnspan=3, sticky="w", pady=(0, 4)
        )
        row += 1
        ttk.Label(frame, text="个人访问令牌").grid(
            row=row, column=0, sticky="w", padx=(0, 6), pady=3
        )
        gitee_token = ttk.Entry(frame, width=42, show="*")
        gitee_token.insert(0, gitee.get("token", ""))
        gitee_token.grid(row=row, column=1, columnspan=2, sticky="ew", pady=3)
        row += 1
        gitee_personal_backup = tk.BooleanVar(
            value=bool(gitee.get("backup_personal", bool(gitee.get("token"))))
        )
        ttk.Checkbutton(
            frame,
            text="备份到 Gitee 个人仓库",
            variable=gitee_personal_backup,
        ).grid(row=row, column=0, columnspan=3, sticky="w", pady=(0, 3))
        row += 1
        ttk.Label(frame, text="企业空间（可选）").grid(
            row=row, column=0, sticky="w", padx=(0, 6), pady=3
        )
        gitee_enterprise = ttk.Entry(frame, width=42)
        gitee_enterprise.insert(0, str(gitee.get("enterprise") or ""))
        gitee_enterprise.grid(row=row, column=1, columnspan=2, sticky="ew", pady=3)
        row += 1
        gitee_enterprise_backup = tk.BooleanVar(
            value=bool(
                gitee.get("backup_enterprise", bool(gitee.get("enterprise")))
            )
        )
        ttk.Checkbutton(
            frame,
            text="备份到 Gitee 企业空间",
            variable=gitee_enterprise_backup,
        ).grid(row=row, column=0, columnspan=3, sticky="w", pady=(0, 3))
        row += 1

        ttk.Label(frame, text="GitHub", style="Section.TLabelframe.Label").grid(
            row=row, column=0, columnspan=3, sticky="w", pady=(10, 4)
        )
        row += 1
        ttk.Label(frame, text="个人访问令牌").grid(
            row=row, column=0, sticky="w", padx=(0, 6), pady=3
        )
        github_token = ttk.Entry(frame, width=42, show="*")
        github_token.insert(0, github.get("token", ""))
        github_token.grid(row=row, column=1, columnspan=2, sticky="ew", pady=3)
        row += 1
        ttk.Label(frame, text="目标空间（可选）").grid(
            row=row, column=0, sticky="w", padx=(0, 6), pady=3
        )
        github_owner = ttk.Entry(frame, width=42)
        github_owner.insert(0, str(github.get("owner") or ""))
        github_owner.grid(row=row, column=1, columnspan=2, sticky="ew", pady=3)
        row += 1
        github_backup = tk.BooleanVar(
            value=bool(github.get("backup", bool(github.get("token"))))
        )
        ttk.Checkbutton(
            frame,
            text="备份到 GitHub",
            variable=github_backup,
        ).grid(row=row, column=0, columnspan=3, sticky="w", pady=(0, 3))
        row += 1

        ttk.Label(frame, text="阿里云效 Codeup", style="Section.TLabelframe.Label").grid(
            row=row, column=0, columnspan=3, sticky="w", pady=(10, 4)
        )
        row += 1
        ttk.Label(frame, text="个人访问令牌").grid(
            row=row, column=0, sticky="w", padx=(0, 6), pady=3
        )
        codeup_token = ttk.Entry(frame, width=42, show="*")
        codeup_token.insert(0, codeup.get("token", ""))
        codeup_token.grid(row=row, column=1, columnspan=2, sticky="ew", pady=3)
        row += 1
        ttk.Label(frame, text="组织名/地域").grid(
            row=row, column=0, sticky="w", padx=(0, 6), pady=3
        )
        saved_codeup_short, saved_codeup_region = split_codeup_org_for_ui(
            codeup.get("org_id") or ""
        )
        codeup_org = ttk.Entry(frame, width=22)
        codeup_org.insert(0, saved_codeup_short)
        codeup_org.grid(row=row, column=1, sticky="ew", pady=3)
        codeup_region_var = tk.StringVar(value=saved_codeup_region)
        codeup_region_combo = ttk.Combobox(
            frame,
            textvariable=codeup_region_var,
            values=[label for label, _code in CODEUP_REGIONS],
            state="readonly",
            width=18,
        )
        codeup_region_combo.grid(row=row, column=2, padx=(6, 0), sticky="e", pady=3)
        row += 1
        ttk.Label(frame, text="克隆账号（可选）").grid(
            row=row, column=0, sticky="w", padx=(0, 6), pady=3
        )
        codeup_clone_user = ttk.Entry(frame, width=42)
        codeup_clone_user.insert(0, str(codeup.get("clone_user") or ""))
        codeup_clone_user.grid(row=row, column=1, columnspan=2, sticky="ew", pady=3)
        row += 1
        ttk.Label(frame, text="克隆密码（可选）").grid(
            row=row, column=0, sticky="w", padx=(0, 6), pady=3
        )
        codeup_clone_password = ttk.Entry(frame, width=42, show="*")
        codeup_clone_password.insert(0, str(codeup.get("clone_password") or ""))
        codeup_clone_password.grid(row=row, column=1, columnspan=2, sticky="ew", pady=3)
        row += 1
        codeup_backup = tk.BooleanVar(
            value=bool(codeup.get("backup", bool(codeup.get("token"))))
        )
        ttk.Checkbutton(
            frame,
            text="备份到阿里云效 Codeup",
            variable=codeup_backup,
        ).grid(row=row, column=0, columnspan=3, sticky="w", pady=(0, 3))
        row += 1

        temp_mode_var = tk.BooleanVar(value=is_temporary_remote_mode())
        ttk.Checkbutton(
            frame,
            text="仅本次运行临时使用（关闭后自动清除）",
            variable=temp_mode_var,
        ).grid(row=row, column=0, columnspan=3, sticky="w", pady=(6, 2))
        row += 1

        ttk.Label(
            frame,
            text=f"存储：{remote_storage_mode_label()}\n"
            "令牌加密保存；Codeup 地域版填短名（如 gitmanager）并选地域，也可直接贴网址。",
            foreground=HINT_COLOR,
            font=HINT_FONT,
            wraplength=440,
            justify="left",
        ).grid(row=row, column=0, columnspan=3, sticky="w", pady=(6, 0))
        row += 1

        buttons = ttk.Frame(frame)
        buttons.grid(row=row, column=0, columnspan=3, sticky="ew", pady=(12, 0))

        def collect_config():
            return {
                "gitee": {
                    "token": gitee_token.get().strip(),
                    "enterprise": gitee_enterprise.get().strip().strip("/"),
                    "backup_personal": bool(gitee_personal_backup.get()),
                    "backup_enterprise": bool(gitee_enterprise_backup.get()),
                },
                "github": {
                    "token": github_token.get().strip(),
                    "owner": parse_github_owner_value(github_owner.get()),
                    "backup": bool(github_backup.get()),
                },
                "codeup": {
                    "token": codeup_token.get().strip(),
                    "org_id": compose_codeup_org_value(
                        codeup_org.get(),
                        CODEUP_REGION_LABEL_TO_CODE.get(codeup_region_var.get(), ""),
                    ),
                    "clone_user": codeup_clone_user.get().strip(),
                    "clone_password": codeup_clone_password.get().strip(),
                    "backup": bool(codeup_backup.get()),
                },
            }

        def save():
            cfg = collect_config()
            temporary = bool(temp_mode_var.get())
            try:
                save_remote_config(cfg, temporary=temporary)
            except Exception as exc:
                record_audit("修改远端设置", "failed", detail=str(exc))
                messagebox.showerror("保存失败", str(exc), parent=dialog)
                return
            record_audit(
                "修改远端设置",
                "success",
                detail="临时内存模式" if temporary else "DPAPI 加密保存",
            )
            self._update_remote_status()
            dialog.destroy()

        def migrate_legacy():
            try:
                migrated = migrate_legacy_remote_config()
                if migrated:
                    record_audit("迁移令牌加密", "success", detail="从远端设置对话框触发迁移并清理明文")
                    messagebox.showinfo("迁移完成", "已迁移到 DPAPI 加密存储，并删除旧版明文文件。", parent=dialog)
                    self._update_remote_status()
                    dialog.destroy()
            except Exception as exc:
                messagebox.showerror("迁移失败", str(exc), parent=dialog)

        def clear_temp():
            set_temp_remote_config(None)
            record_audit("清除临时令牌", "success", detail="已清除内存中的临时令牌")
            self._update_remote_status()
            dialog.destroy()

        if has_legacy_plaintext_token_file():
            ttk.Button(buttons, text="迁移并删除旧明文文件", command=migrate_legacy).pack(
                side="left"
            )
        if is_temporary_remote_mode():
            ttk.Button(buttons, text="清除临时令牌", command=clear_temp).pack(
                side="left", padx=(6, 0)
            )
        ttk.Button(buttons, text="取消", command=dialog.destroy).pack(side="right")
        ttk.Button(buttons, text="保存", command=save).pack(side="right", padx=(0, 8))

    def _push_remote(self, force_push=False):
        if self.busy:
            return
        if self.current_project is None:
            messagebox.showwarning(
                "未选择工程", "请先点击“选择备份工程...”选择要备份的工程。"
            )
            return
        config = load_remote_config()
        targets, errors = build_backup_targets(config)
        if errors:
            messagebox.showwarning("远端备份配置不完整", "\n".join(errors))
            return
        if not targets:
            messagebox.showwarning(
                "未选择备份目标", "请先点击“远端设置...”勾选要备份到的远端。"
            )
            return

        def target_label(platform, label):
            base = PLATFORM_SPECS[platform]["label"]
            return f"{base}（{label}）" if label else base

        project_name = self.current_project.name
        try:
            oversized = find_large_git_files()
        except Exception:
            oversized = []
        if oversized:
            messagebox.showwarning("无法备份到远端", oversized_files_message(oversized))
            return
        labels = "、".join(
            target_label(platform, label)
            for platform, label, _owner, _host in targets
        )
        default_repo = resolve_project_remote_repo_name(self.current_project)
        default_subdir = resolve_project_remote_subdir(self.current_project)
        chosen_repo = default_repo
        chosen_subdir = default_subdir
        chosen_owner_override = None

        if not force_push:
            dlg = tk.Toplevel(self)
            dlg.title("备份到远端")
            dlg.transient(self)
            dlg.grab_set()
            dlg.resizable(False, False)
            frame = ttk.Frame(dlg, padding=(18, 16))
            frame.pack(fill="both", expand=True)

            ttk.Label(
                frame,
                text=f"备份「{project_name}」 → {labels}",
                font=("Microsoft YaHei UI", 10, "bold"),
            ).grid(row=0, column=0, columnspan=3, sticky="w", pady=(0, 10))

            ttk.Label(frame, text="目标仓库").grid(
                row=1, column=0, sticky="w", padx=(0, 10), pady=5
            )
            repo_var = tk.StringVar(value=default_repo)
            repo_combo = ttk.Combobox(frame, textvariable=repo_var, width=28)
            repo_combo.grid(row=1, column=1, sticky="ew", pady=5)

            repo_status = ttk.Label(
                frame,
                text="正在获取已有仓库列表...",
                foreground="#5f6368",
                font=("Microsoft YaHei UI", 8),
            )
            repo_status.grid(row=2, column=1, columnspan=2, sticky="w", pady=(0, 4))

            def load_repo_choices():
                refresh_btn.configure(state="disabled")
                repo_status.configure(text="正在获取已有仓库列表...", foreground="#5f6368")

                def worker():
                    names, errs = fetch_repos_for_targets(targets, config)

                    def apply():
                        if not dlg.winfo_exists():
                            return
                        refresh_btn.configure(state="normal")
                        repo_combo.configure(values=names)
                        if names:
                            repo_status.configure(
                                text=f"已加载 {len(names)} 个仓库（也可直接输入新名称）",
                                foreground="#1b5e20",
                            )
                        elif errs:
                            short_err = str(errs[0]).replace("\n", " ").strip()
                            if len(short_err) > 48:
                                short_err = short_err[:48] + "..."
                            log_event(f"获取目标仓库列表失败：{errs[0]}")
                            repo_status.configure(
                                text=f"获取失败：{short_err}",
                                foreground="#b00020",
                            )
                        else:
                            repo_status.configure(
                                text="暂无已有仓库，可直接输入名称自动创建",
                                foreground="#5f6368",
                            )

                    try:
                        dlg.after(0, apply)
                    except tk.TclError:
                        pass

                threading.Thread(target=worker, daemon=True).start()

            refresh_btn = ttk.Button(frame, text="刷新列表", command=load_repo_choices)
            refresh_btn.grid(row=1, column=2, padx=(8, 0), pady=5)

            ttk.Label(frame, text="子目录（可选）").grid(
                row=3, column=0, sticky="w", padx=(0, 10), pady=5
            )
            subdir_var = tk.StringVar(value=default_subdir)
            ttk.Entry(frame, textvariable=subdir_var, width=28).grid(
                row=3, column=1, columnspan=2, sticky="ew", pady=5
            )

            ttk.Label(
                frame,
                text="留空传至根目录；填写如 实验1 仅更新该文件夹（默认安全推送）。",
                foreground=HINT_COLOR,
                font=HINT_FONT,
                wraplength=430,
                justify="left",
            ).grid(row=4, column=0, columnspan=3, sticky="w", pady=(8, 0))
            frame.columnconfigure(1, weight=1)
            dlg.minsize(460, 0)

            decision = {"ok": False, "repo": default_repo, "subdir": default_subdir, "owner": None}

            def confirm_go():
                raw_repo = repo_var.get().strip()
                owner_override = None
                if "/" in raw_repo:
                    owner_override, rname = raw_repo.split("/", 1)
                    owner_override = owner_override.strip()
                    rname = rname.strip()
                else:
                    rname = raw_repo
                if not re.fullmatch(r"[A-Za-z0-9._-]+", rname):
                    messagebox.showwarning(
                        "仓库名无效", "仓库名只能包含字母、数字、点、下划线和短横线。", parent=dlg
                    )
                    return
                try:
                    rsub = normalize_remote_subdir(subdir_var.get())
                except GitError as exc:
                    messagebox.showwarning("子目录无效", str(exc), parent=dlg)
                    return
                upsert_registry_project(
                    self.current_project,
                    remote_repo_name=rname,
                    remote_subdir=rsub,
                )
                decision["ok"] = True
                decision["repo"] = rname
                decision["subdir"] = rsub
                decision["owner"] = owner_override
                dlg.destroy()

            btns = ttk.Frame(frame)
            btns.grid(row=5, column=0, columnspan=3, sticky="e", pady=(14, 0))
            ttk.Button(btns, text="取消", command=dlg.destroy).pack(side="right")
            ttk.Button(btns, text="开始备份", command=confirm_go).pack(side="right", padx=(0, 8))
            dlg.after(80, load_repo_choices)
            repo_combo.focus_set()
            self.wait_window(dlg)
            if not decision["ok"]:
                return
            chosen_repo = decision["repo"]
            chosen_subdir = decision["subdir"]
            chosen_owner_override = decision["owner"]

        self._reset_download_metrics("upload")

        def task():
            lines = []
            last_head = None
            last_dest = ""
            total = len(targets)
            for index, (platform, label, owner, host) in enumerate(targets):
                token = config[platform]["token"]
                effective_owner = chosen_owner_override if (chosen_owner_override and platform == "github") else owner

                def report(progress, index=index, total=total):
                    item = dict(progress)
                    percent = item.get("percent")
                    if percent is not None:
                        item["percent"] = int((index * 100 + percent) / total)
                    self._update_download_progress(item)

                if chosen_subdir and not force_push:
                    owner_result, repo_name, head = push_project_subdir_to_remote(
                        platform,
                        token,
                        chosen_subdir,
                        private=True,
                        progress_callback=report,
                        repo_name=chosen_repo,
                        owner=effective_owner,
                        host=host,
                    )
                else:
                    owner_result, repo_name, head = push_project_to_remote(
                        platform,
                        token,
                        private=True,
                        progress_callback=report,
                        repo_name=chosen_repo,
                        owner=effective_owner,
                        host=host,
                        force_push=force_push,
                    )
                last_head = head
                destination = (
                    f"{host}/{owner_result}/{repo_name}"
                    if host
                    else f"{owner_result}/{repo_name}"
                )
                if chosen_subdir:
                    destination += f"/{chosen_subdir}"
                last_dest = destination
                lines.append(
                    f"{target_label(platform, label)}：已推送到 {destination}（{head[:12]}）"
                )
            return "\n".join(lines), last_head, last_dest

        def success(payload):
            summary, last_head, last_dest = payload
            update_registry_project_sync(
                self.current_project,
                head=last_head,
                synced_at=datetime.now().strftime("%Y-%m-%d %H:%M:%S"),
                result="远端成功（强推）" if force_push else "远端成功",
                error="",
            )
            record_audit(
                "强制覆盖远端" if force_push else "备份到远端",
                "success",
                project=project_name,
                target_repo=last_dest,
                detail=f"HEAD={(last_head or '')[:12]}",
            )
            self._apply_queued_download_progress()
            self._clear_download_progress()
            self._set_busy(False, f"远端备份完成（{project_name}）")
            messagebox.showinfo("远端备份完成", summary)
            self._update_remote_status()
            self._refresh_batch_overview()

        def handle_conflict():
            record_audit(
                "备份到远端",
                "denied",
                project=project_name,
                detail="检测到远端更新或分叉，已拦截默认覆盖",
            )

        self._run_worker(
            task,
            success,
            f"远端备份失败（{project_name}）",
            f"正在备份到远端（{project_name}），请稍候...",
            failure=handle_conflict,
        )

    def _reset_download_metrics(self, direction="download"):
        self._clear_download_progress()
        self.last_download_percent = None
        self.last_download_size = None
        self.last_download_speed = None
        self.last_download_size_bytes = None
        self.last_download_speed_bytes = None
        is_upload = direction == "upload"
        self.download_percent_label.configure(text="百分比：--")
        self.download_size_label.configure(
            text="已上传：--" if is_upload else "已下载：--"
        )
        self.download_speed_label.configure(text="速率：--")
        self.download_eta_label.configure(text="剩余时间：--")
        self.download_file_label.configure(
            text="正在上传的文件：--" if is_upload else "正在下载的文件：--"
        )

    def _clear_download_progress(self):
        while True:
            try:
                self.download_progress_queue.get_nowait()
            except queue.Empty:
                break

    def _stop_remote_download(self):
        global ACTIVE_DOWNLOAD, DOWNLOAD_CANCEL_EVENT
        process = ACTIVE_DOWNLOAD
        if not process:
            return
        ACTIVE_DOWNLOAD = None
        if DOWNLOAD_CANCEL_EVENT is None:
            DOWNLOAD_CANCEL_EVENT = threading.Event()
        DOWNLOAD_CANCEL_EVENT.set()
        self.worker_generation += 1
        terminate_active_download(process)
        self._set_busy(False, "下载已停止，已下载文件会保留。")
        self.download_percent_label.configure(text="百分比：已停止")
        self.download_speed_label.configure(text="速率：已停止")
        self.download_eta_label.configure(text="剩余时间：已停止")
        self._restore_project_after_download(
            "下载已停止。可点击“重新下载”在原目录重新下载。"
        )

    def _resume_remote_download(self):
        global DOWNLOAD_CANCEL_EVENT
        if self.busy:
            return
        state = load_state()
        target_text = state.get("download_resume_target")
        repo_name = state.get("download_resume_repo")
        platform = state.get("download_resume_platform")
        if not target_text or not repo_name or not platform:
            messagebox.showwarning("没有可重新下载的任务", "没有找到已停止的下载。")
            return
        target_dir = Path(target_text)
        if not (target_dir / ".git").is_dir():
            messagebox.showwarning("无法重新下载", f"目标目录不是可重新下载的未完成克隆：{target_dir}")
            return
        if platform == "public":
            repo_url = state.get("download_resume_url") or ""
            if not repo_url:
                messagebox.showwarning("无法重新下载", "没有找到公开仓库地址。")
                return
            self._begin_public_download(repo_url, target_dir, True, repo_name)
            return

        config = load_remote_config()
        entry = config.get(platform) or {}
        token = entry.get("token", "")
        if not token:
            messagebox.showwarning("未配置远端", "请先重新配置远端令牌。")
            return

        DOWNLOAD_CANCEL_EVENT = threading.Event()
        self._download_previous_project = self.current_project
        self._reset_download_metrics()

        def task():
            return resume_remote_repo(
                platform,
                token,
                repo_name,
                target_dir,
                progress_callback=self._update_download_progress,
                cancel_event=DOWNLOAD_CANCEL_EVENT,
            )

        def success(path):
            self._apply_queued_download_progress()
            self._clear_download_progress()
            self._set_busy(False, f"重新下载完成：{path}")
            messagebox.showinfo("下载完成", f"工程已恢复到：{path}")

            def finalize():
                self._download_previous_project = None
                parent = path.parent.resolve()
                if WORKSPACE_ROOT is None or WORKSPACE_ROOT.resolve() != parent:
                    save_workspace(parent)
                save_selected_project(path)
                upsert_registry_project(path)
                self._sync_project_combo()
                self._activate_project(path)
                self._refresh_batch_overview()

            self.after(0, finalize)

        def failure():
            self._restore_project_after_download(f"重新下载失败（{repo_name}）")

        self._run_worker(
            task,
            success,
            f"重新下载失败（{repo_name}）",
            f"正在重新下载：{repo_name}",
            failure=failure,
        )
        self._show_downloading_project(target_dir)

    def _begin_public_download(self, repo_url, target_dir, clear_target, repo_name):
        global DOWNLOAD_CANCEL_EVENT
        DOWNLOAD_CANCEL_EVENT = threading.Event()
        self._download_previous_project = self.current_project
        self._reset_download_metrics()
        state = load_state()
        state["download_resume_target"] = str(target_dir)
        state["download_resume_repo"] = repo_name
        state["download_resume_platform"] = "public"
        state["download_resume_url"] = repo_url
        save_state(state)

        def task():
            return clone_public_repo(
                repo_url,
                target_dir,
                clear_target=clear_target,
                progress_callback=self._update_download_progress,
                cancel_event=DOWNLOAD_CANCEL_EVENT,
            )

        def success(path):
            self._apply_queued_download_progress()
            self._clear_download_progress()
            self._set_busy(False, f"已下载工程：{path.name}")
            messagebox.showinfo("下载完成", f"工程已下载到：{path}")

            def finalize():
                self._download_previous_project = None
                parent = path.parent.resolve()
                if WORKSPACE_ROOT is None or WORKSPACE_ROOT.resolve() != parent:
                    save_workspace(parent)
                save_selected_project(path)
                upsert_registry_project(path)
                self._sync_project_combo()
                self._activate_project(path)
                self._refresh_batch_overview()

            self.after(0, finalize)

        def failure():
            self._restore_project_after_download(f"下载失败（{repo_name}）")

        self._run_worker(
            task,
            success,
            f"下载失败（{repo_name}）",
            f"正在从分享地址下载：{repo_name}",
            failure=failure,
        )
        self._show_downloading_project(Path(target_dir))

    def _restore_public_share(self):
        if self.busy:
            return
        dialog = tk.Toplevel(self)
        dialog.title("从分享地址下载工程")
        dialog.transient(self)
        dialog.resizable(False, False)
        frame = ttk.Frame(dialog, padding=16)
        frame.pack(fill="both", expand=True)

        default_url = ""
        try:
            clipboard_text = self.clipboard_get().strip()
            if re.match(r"^https?://", clipboard_text, re.IGNORECASE):
                default_url = clipboard_text
        except tk.TclError:
            pass

        ttk.Label(frame, text="公开仓库地址").grid(
            row=0, column=0, sticky="w", padx=(0, 6), pady=4
        )
        url_var = tk.StringVar(value=default_url)
        url_entry = ttk.Entry(frame, textvariable=url_var, width=46)
        url_entry.grid(row=0, column=1, columnspan=2, sticky="ew", pady=4)

        ttk.Label(frame, text="保存目录").grid(
            row=1, column=0, sticky="w", padx=(0, 6), pady=4
        )
        target_var = tk.StringVar(value=str(WORKSPACE_ROOT or APP_DIR))
        ttk.Entry(frame, textvariable=target_var, width=32).grid(
            row=1, column=1, sticky="ew", pady=4
        )
        ttk.Button(frame, text="选择...", command=lambda: choose_target()).grid(
            row=1, column=2, padx=(6, 0), pady=4
        )

        ttk.Label(
            frame,
            text="例如：https://gitee.com/账号/ProjectA-share 或 https://github.com/账号/ProjectA-share.git\n"
                 "所选目录作为工程父目录；会在其下创建“仓库名”子文件夹。首次完整下载，之后可在该目录执行 git pull 只下载变化内容。",
            foreground=HINT_COLOR,
            font=HINT_FONT,
            wraplength=440,
            justify="left",
        ).grid(row=2, column=0, columnspan=3, sticky="w", pady=(6, 0))

        def choose_target():
            dialog.attributes("-topmost", False)
            selected = filedialog.askdirectory(
                parent=self,
                title="选择保存工程的文件夹",
                initialdir=target_var.get() or str(APP_DIR),
            )
            if selected:
                target_var.set(selected)
            dialog.lift()

        def do_download():
            try:
                repo_url = normalize_public_repo_url(url_var.get())
                repo_name = derive_repo_name_from_url(repo_url)
            except GitError as exc:
                messagebox.showwarning("地址无效", str(exc), parent=dialog)
                return
            save_text = target_var.get().strip()
            if not save_text:
                messagebox.showwarning("目录无效", "请选择保存目录。", parent=dialog)
                return
            save_dir = Path(save_text)
            if not save_dir.is_absolute():
                messagebox.showwarning(
                    "目录无效", "请选择或输入绝对路径，例如 D:\\Projects。", parent=dialog
                )
                return
            target_dir = (save_dir / repo_name).resolve()
            if target_dir.exists() and not target_dir.is_dir():
                messagebox.showwarning(
                    "目录无效", f"目标路径已存在且不是文件夹：{target_dir}", parent=dialog
                )
                return
            clear_target = False
            if target_dir.exists() and any(target_dir.iterdir()):
                clear_target = messagebox.askyesno(
                    "目标目录非空",
                    f"目标文件夹不是空目录：{target_dir}\n\n"
                    "是否清空此目录中的全部现有内容，然后下载公开工程？\n"
                    "此操作不可撤销。",
                    parent=dialog,
                )
                if not clear_target:
                    return
            dialog.destroy()
            self._begin_public_download(repo_url, target_dir, clear_target, repo_name)

        buttons = ttk.Frame(frame)
        buttons.grid(row=3, column=0, columnspan=3, sticky="e", pady=(12, 0))
        ttk.Button(buttons, text="取消", command=dialog.destroy).pack(side="right")
        ttk.Button(buttons, text="下载", command=do_download).pack(side="right", padx=(0, 8))
        url_entry.focus_set()

    def _restore_remote(self):
        if self.busy:
            return
        platforms = enabled_remote_platforms()
        if not platforms:
            messagebox.showwarning(
                "未配置远端", "请先点击“远端设置...”填写 Gitee 或 GitHub 令牌。"
            )
            return
        config = load_remote_config()

        dialog = tk.Toplevel(self)
        dialog.title("从远端下载工程")
        dialog.transient(self)
        dialog.resizable(False, False)
        frame = ttk.Frame(dialog, padding=16)
        frame.pack(fill="both", expand=True)

        ttk.Label(frame, text="平台").grid(row=0, column=0, sticky="w", padx=(0, 6), pady=4)
        platform_var = tk.StringVar(value=PLATFORM_SPECS[platforms[0]]["label"])
        platform_combo = ttk.Combobox(
            frame,
            textvariable=platform_var,
            values=[PLATFORM_SPECS[p]["label"] for p in platforms],
            state="readonly",
            width=22,
        )
        platform_combo.grid(row=0, column=1, sticky="ew", pady=4)

        ttk.Label(frame, text="远端仓库").grid(row=1, column=0, sticky="w", padx=(0, 6), pady=4)
        repo_var = tk.StringVar()
        repo_combo = ttk.Combobox(frame, textvariable=repo_var, width=22)
        repo_combo.grid(row=1, column=1, sticky="ew", pady=4)
        ttk.Button(frame, text="获取仓库列表", command=lambda: fetch_repos()).grid(
            row=1, column=2, padx=(6, 0), pady=4
        )

        ttk.Label(frame, text="子目录（可选）").grid(row=2, column=0, sticky="w", padx=(0, 6), pady=4)
        subdir_var = tk.StringVar()
        ttk.Entry(frame, textvariable=subdir_var, width=30).grid(
            row=2, column=1, columnspan=2, sticky="ew", pady=4
        )

        ttk.Label(frame, text="保存目录").grid(row=3, column=0, sticky="w", padx=(0, 6), pady=4)
        target_var = tk.StringVar(value=str(WORKSPACE_ROOT or APP_DIR))
        ttk.Entry(frame, textvariable=target_var, width=30).grid(
            row=3, column=1, sticky="ew", pady=4
        )
        ttk.Button(frame, text="选择...", command=lambda: choose_target()).grid(
            row=3, column=2, padx=(6, 0), pady=4
        )

        ttk.Label(
            frame,
            text="子目录留空下载整仓；保存到「所选目录\\仓库名」。",
            foreground=HINT_COLOR,
            font=HINT_FONT,
            wraplength=420,
            justify="left",
        ).grid(row=4, column=0, columnspan=3, sticky="w", pady=(6, 0))
        frame.columnconfigure(1, weight=1)

        def choose_target():
            dialog.attributes("-topmost", False)
            selected = filedialog.askdirectory(
                parent=self,
                title="选择要恢复到的文件夹",
                initialdir=target_var.get() or str(APP_DIR),
            )
            if selected:
                target_var.set(selected)
            dialog.lift()

        def fetch_repos():
            platform = platform_by_label(platform_var.get())
            if platform is None:
                return
            repo_combo.configure(state="normal")
            repo_combo.set("")
            try:
                names = list_remote_repos(platform, config[platform]["token"])
            except Exception as exc:
                messagebox.showerror("获取失败", str(exc), parent=dialog)
                return
            repo_combo.configure(values=names)
            if names:
                repo_combo.current(0)

        def do_clone():
            global DOWNLOAD_CANCEL_EVENT
            platform = platform_by_label(platform_var.get())
            if platform is None:
                return
            repo_name = repo_var.get().strip()
            if not repo_name:
                messagebox.showwarning(
                    "未选择仓库", "请先点击“获取仓库列表”并选择仓库，或直接输入仓库名。", parent=dialog
                )
                return
            target_dir = Path(target_var.get().strip())
            if not target_dir.is_absolute():
                messagebox.showwarning("目录无效", "请选择或输入绝对路径，例如 D:\\GitTest。", parent=dialog)
                return
            target_dir = target_dir / repo_name.split("/")[-1]
            target_var.set(str(target_dir))
            clear_target = False
            if target_dir.exists() and any(target_dir.iterdir()):
                clear_target = messagebox.askyesno(
                    "目标目录非空",
                    f"目标文件夹不是空目录：{target_dir}\n\n"
                    "是否清空此目录中的全部现有内容，然后恢复远端工程？\n"
                    "此操作不可撤销。",
                    parent=dialog,
                )
                if not clear_target:
                    return
            try:
                chosen_subdir = normalize_remote_subdir(subdir_var.get())
            except GitError as exc:
                messagebox.showwarning("子目录无效", str(exc), parent=dialog)
                return
            token = config[platform]["token"]
            DOWNLOAD_CANCEL_EVENT = threading.Event()
            self._download_previous_project = self.current_project
            self._reset_download_metrics()

            def task():
                return clone_remote_repo(
                    platform,
                    token,
                    repo_name,
                    target_dir,
                    clear_target=clear_target,
                    progress_callback=self._update_download_progress,
                    cancel_event=DOWNLOAD_CANCEL_EVENT,
                    subdir=chosen_subdir,
                )

            def success(path):
                self._apply_queued_download_progress()
                self._clear_download_progress()
                self._set_busy(False, f"已下载工程：{path.name}")
                messagebox.showinfo("下载完成", f"工程已下载到：{path}")

                def finalize():
                    self._download_previous_project = None
                    parent = path.parent.resolve()
                    if WORKSPACE_ROOT is None or WORKSPACE_ROOT.resolve() != parent:
                        save_workspace(parent)
                    save_selected_project(path)
                    upsert_registry_project(path)
                    self._sync_project_combo()
                    self._activate_project(path)
                    self._refresh_batch_overview()

                self.after(0, finalize)

            def failure():
                self._restore_project_after_download(f"下载失败（{repo_name}）")

            self._run_worker(
                task,
                success,
                f"下载失败（{repo_name}）",
                f"正在从 {PLATFORM_SPECS[platform]['label']} 下载，请稍候...",
                failure=failure,
            )
            self._show_downloading_project(target_dir)
            dialog.destroy()

        buttons = ttk.Frame(frame)
        buttons.grid(row=5, column=0, columnspan=3, sticky="e", pady=(12, 0))
        ttk.Button(buttons, text="取消", command=dialog.destroy).pack(side="right")
        ttk.Button(buttons, text="下载", command=do_clone).pack(side="right", padx=(0, 8))

    def _open_root(self):
        if ROOT is not None and ROOT.is_dir():
            subprocess.Popen(["explorer.exe", str(ROOT)])

    def _open_log(self):
        ensure_log_file()
        try:
            os.startfile(str(LOG_PATH))
        except OSError:
            subprocess.Popen(["notepad.exe", str(LOG_PATH)])


if __name__ == "__main__":
    if len(sys.argv) >= 4 and sys.argv[1] == "--clone-worker":
        run_clone_worker(
            sys.argv[2],
            sys.argv[3],
            use_stdin_config="--stdin-config" in sys.argv[4:],
        )
    else:
        GitGui().mainloop()
