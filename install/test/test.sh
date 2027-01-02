#!/bin/sh
# Installer checks for Linux x86-64. Needs python3 for the local release server.
#
# usage: test.sh OLD_ARCHIVE NEW_ARCHIVE
# OLD_ARCHIVE is the 0.9.1 archive, NEW_ARCHIVE is the 0.9.2 archive.

set -u

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../.." && pwd)
OLD_ARCHIVE=${1:-${FORTIS_TEST_OLD:-}}
NEW_ARCHIVE=${2:-${FORTIS_TEST_NEW:-}}
if [ -z "$OLD_ARCHIVE" ] || [ -z "$NEW_ARCHIVE" ]; then
    echo "usage: test.sh OLD_ARCHIVE NEW_ARCHIVE" >&2
    exit 2
fi
[ -f "$OLD_ARCHIVE" ] || { echo "missing $OLD_ARCHIVE" >&2; exit 2; }
[ -f "$NEW_ARCHIVE" ] || { echo "missing $NEW_ARCHIVE" >&2; exit 2; }

REAL_HOME=${HOME:?}
if [ -n "${TMPDIR:-}" ]; then
    TMP_BASE=$TMPDIR
elif [ -d "$REAL_HOME/fortis-install" ]; then
    TMP_BASE="$REAL_HOME/fortis-install"
else
    TMP_BASE=/tmp
fi
mkdir -p "$TMP_BASE"
WORK=$(mktemp -d "$TMP_BASE/fortis-install-test.XXXXXX")
SERVER_PID=""
KEEP=${FORTIS_TEST_KEEP:-}

cleanup() {
    if [ -n "$SERVER_PID" ]; then
        kill "$SERVER_PID" 2>/dev/null || true
        wait "$SERVER_PID" 2>/dev/null || true
        SERVER_PID=""
    fi
    if [ "${KEEP:-}" = "1" ]; then
        printf 'work kept in %s\n' "$WORK"
    else
        rm -rf "$WORK"
    fi
}
trap cleanup EXIT

TEST_HOME="$WORK/Дом с пробелами"
mkdir -p "$TEST_HOME"
export HOME="$TEST_HOME"
export USERPROFILE="$TEST_HOME"
unset FORTIS_CURRENT FORTIS_VERSION FORTIS_NO_MODIFY_PATH FORTIS_LLVM_BIN LLVM_SYS_211_PREFIX FORTIS_OPT
export FORTIS_RELEASES=""

ARCHIVE="fortis-x86_64-unknown-linux-gnu.tar.gz"
V_OLD="0.9.1"
V_NEW="0.9.2"
V_BADSUM="0.9.3"
V_CUT="0.9.4"
V_WRONG="0.9.5"
MARKER="# added by fortis installer"
SERVER_ROOT="$WORK/server"
SERVER_LOG="$WORK/server.log"
PORT_FILE="$WORK/port"
mkdir -p "$SERVER_ROOT"

python3 "$HERE/server.py" --root "$SERVER_ROOT" --port-file "$PORT_FILE" --log "$SERVER_LOG" \
    >"$WORK/server.out" 2>"$WORK/server.err" &
SERVER_PID=$!
_i=0
while [ ! -s "$PORT_FILE" ]; do
    _i=$((_i + 1))
    if [ "$_i" -gt 100 ]; then
        echo "server did not start" >&2
        cat "$WORK/server.err" >&2
        exit 1
    fi
    sleep 0.1
done
PORT=$(cat "$PORT_FILE")
BASE="http://127.0.0.1:$PORT"
export FORTIS_RELEASES="$BASE"

PASS=0
FAIL=0
ok() { PASS=$((PASS + 1)); printf 'PASS: %s\n' "$1"; }
bad() { FAIL=$((FAIL + 1)); printf 'FAIL: %s\n' "$1" >&2; }

LAST_OUT=""
LAST_ERR=""
LAST_CODE=1
OUT_FILE="$WORK/last.out"
ERR_FILE="$WORK/last.err"
run_capture() {
    "$@" >"$OUT_FILE" 2>"$ERR_FILE"
    LAST_CODE=$?
    LAST_OUT=$(cat "$OUT_FILE")
    LAST_ERR=$(cat "$ERR_FILE")
}

expect_code() {
    if [ "$LAST_CODE" -eq "$1" ]; then
        ok "$2"
    else
        bad "$2 (exit $LAST_CODE, expected $1; out='$LAST_OUT'; err='$LAST_ERR')"
    fi
}

expect_contains() {
    case "$2" in
        *"$3"*) ok "$1" ;;
        *) bad "$1 (missing '$3' in '$2')" ;;
    esac
}

expect_not_contains() {
    case "$2" in
        *"$3"*) bad "$1 (unexpected '$3' in '$2')" ;;
        *) ok "$1" ;;
    esac
}

expect_equal() {
    if [ "$2" = "$3" ]; then
        ok "$1"
    else
        bad "$1 (got '$2', expected '$3')"
    fi
}

clear_log() {
    sleep 0.1
    : > "$SERVER_LOG"
}

check_clean() {
    _ver=$1
    _label=$2
    run_capture "$TEST_HOME/.fortis/bin/fortis" --version
    if [ "$LAST_CODE" -eq 0 ] && [ "$LAST_OUT" = "fortis $_ver" ]; then
        ok "$_label: version is $_ver"
    else
        bad "$_label: expected fortis $_ver, got exit $LAST_CODE out='$LAST_OUT' err='$LAST_ERR'"
    fi
    _leftover=$(find "$TEST_HOME/.fortis" \( -name '.tmp*' -o -name '.lock' -o -name '*.fortis-old' \) -print 2>/dev/null)
    if [ -z "$_leftover" ]; then
        ok "$_label: no temporary files remain"
    else
        bad "$_label: temporary files remain: $_leftover"
    fi
}

count_marker() {
    if [ -f "$1" ]; then
        grep -Fc "$MARKER" "$1" 2>/dev/null || true
    else
        printf '0\n'
    fi
}

expect_error_line() {
    _label=$1
    _lines=$(printf '%s\n' "$LAST_ERR" | grep -c '^error: ')
    if [ "$_lines" -eq 1 ]; then
        ok "$_label: one error line"
    else
        bad "$_label: expected one 'error: ' line, got stderr '$LAST_ERR'"
    fi
}

make_sums() {
    _dir=$1
    _name=$2
    _hash=$(sha256sum "$_dir/$_name" | awk '{print $1}')
    printf '%s  %s\n' "$_hash" "$_name" > "$_dir/SHA256SUMS"
}

mkdir -p "$SERVER_ROOT/releases/latest/download"
cp "$ROOT/install/install.sh" "$SERVER_ROOT/releases/latest/download/install.sh"
printf 'anything\n' > "$SERVER_ROOT/releases/latest/ignored"

make_release() {
    _ver=$1
    _src=$2
    _dir="$SERVER_ROOT/releases/download/v$_ver"
    mkdir -p "$_dir"
    cp "$_src" "$_dir/$ARCHIVE"
    make_sums "$_dir" "$ARCHIVE"
}
make_release "$V_OLD" "$OLD_ARCHIVE"
make_release "$V_NEW" "$NEW_ARCHIVE"
make_release "$V_BADSUM" "$NEW_ARCHIVE"
make_release "$V_CUT" "$NEW_ARCHIVE"
touch "$SERVER_ROOT/truncate-$V_CUT"
make_release "$V_WRONG" "$OLD_ARCHIVE"
printf '%064d  %s\n' 0 "$ARCHIVE" > "$SERVER_ROOT/releases/download/v$V_BADSUM/SHA256SUMS"
printf '%s\n' "$V_OLD" > "$SERVER_ROOT/latest.txt"

printf 'export KEEP_ME=1' > "$TEST_HOME/.bashrc"
printf 'export ZSH_KEEP=2\n' > "$TEST_HOME/.zshrc"
mkdir -p "$TEST_HOME/.config/fish"
printf 'set -g fish_greeting none\n' > "$TEST_HOME/.config/fish/other.fish"

# ---- first installation ----------------------------------------------------
clear_log
run_capture sh "$ROOT/install/install.sh"
expect_code 0 "first installation"
EXPECTED=$(printf 'installing fortis %s\ndownloading... ok\nchecksum... ok\nupdated to %s\nchanges: %s/tag/v%s' \
    "$V_OLD" "$V_OLD" "$BASE" "$V_OLD")
expect_equal "first installation output" "$LAST_OUT" "$EXPECTED"
for _file in \
    "$TEST_HOME/.fortis/bin/fortis" \
    "$TEST_HOME/.fortis/bin/libfortis_runtime.a" \
    "$TEST_HOME/.fortis/llvm/bin/opt" \
    "$TEST_HOME/.fortis/llvm/bin/llc" \
    "$TEST_HOME/.fortis/LICENSE-APACHE" \
    "$TEST_HOME/.fortis/LICENSE-MIT" \
    "$TEST_HOME/.fortis/LLVM-LICENSE.TXT"; do
    if [ -f "$_file" ]; then ok "first installation: $(basename "$_file") installed"; else bad "first installation: missing $_file"; fi
done
check_clean "$V_OLD" "first installation"
for _file in "$TEST_HOME/.profile" "$TEST_HOME/.bashrc" "$TEST_HOME/.zshrc" "$TEST_HOME/.config/fish/conf.d/fortis.fish"; do
    if [ "$(count_marker "$_file")" = "1" ]; then
        ok "PATH marker once in $(basename "$_file")"
    else
        bad "PATH marker count in $_file is $(count_marker "$_file")"
    fi
done
expect_contains "bashrc content kept" "$(cat "$TEST_HOME/.bashrc")" "KEEP_ME=1"
expect_contains "profile points at bin" "$(cat "$TEST_HOME/.profile")" ".fortis/bin"
expect_contains "fish uses fish_add_path" "$(cat "$TEST_HOME/.config/fish/conf.d/fortis.fish")" "fish_add_path"
expect_contains "no PATH change in fish other" "$(cat "$TEST_HOME/.config/fish/other.fish")" "fish_greeting none"

# ---- installation again: no second PATH entry ------------------------------
clear_log
run_capture sh "$ROOT/install/install.sh"
expect_code 0 "installation again"
EXPECTED=$(printf 'installing fortis %s\ndownloading... ok\nchecksum... ok\nupdated to %s\nchanges: %s/tag/v%s' \
    "$V_OLD" "$V_OLD" "$BASE" "$V_OLD")
expect_equal "installation again output" "$LAST_OUT" "$EXPECTED"
for _file in "$TEST_HOME/.profile" "$TEST_HOME/.bashrc" "$TEST_HOME/.zshrc" "$TEST_HOME/.config/fish/conf.d/fortis.fish"; do
    if [ "$(count_marker "$_file")" = "1" ]; then
        ok "second install: marker still once in $(basename "$_file")"
    else
        bad "second install: marker count in $_file is $(count_marker "$_file")"
    fi
done
check_clean "$V_OLD" "installation again"

# ---- installer latest message, nothing downloaded --------------------------
clear_log
run_capture env FORTIS_CURRENT="$V_OLD" sh "$ROOT/install/install.sh"
expect_code 0 "installer latest message"
expect_equal "installer latest output" "$LAST_OUT" "fortis $V_OLD is the latest version"
if grep -q '/download/' "$SERVER_LOG"; then
    bad "installer latest downloaded something: $(cat "$SERVER_LOG")"
else
    ok "installer latest downloaded no archive"
fi
check_clean "$V_OLD" "installer latest message"

# ---- update from old to new ------------------------------------------------
printf '%s\n' "$V_NEW" > "$SERVER_ROOT/latest.txt"
clear_log
run_capture "$TEST_HOME/.fortis/bin/fortis" update
expect_code 0 "update from old to new"
EXPECTED=$(printf 'fortis %s -> %s\ndownloading... ok\nchecksum... ok\nupdated to %s\nchanges: %s/tag/v%s' \
    "$V_OLD" "$V_NEW" "$V_NEW" "$BASE" "$V_NEW")
expect_equal "update old to new output" "$LAST_OUT" "$EXPECTED"
check_clean "$V_NEW" "update from old to new"
for _file in "$TEST_HOME/.profile" "$TEST_HOME/.bashrc" "$TEST_HOME/.zshrc" "$TEST_HOME/.config/fish/conf.d/fortis.fish"; do
    if [ "$(count_marker "$_file")" = "1" ]; then
        ok "update: marker still once in $(basename "$_file")"
    else
        bad "update: marker count in $_file is $(count_marker "$_file")"
    fi
done

# ---- update on newest version downloads nothing ----------------------------
clear_log
run_capture "$TEST_HOME/.fortis/bin/fortis" update
expect_code 0 "update on newest"
expect_equal "update on newest output" "$LAST_OUT" "fortis $V_NEW is the latest version"
if grep -q "$ARCHIVE\|SHA256SUMS" "$SERVER_LOG"; then
    bad "update on newest downloaded an archive: $(cat "$SERVER_LOG")"
else
    ok "update on newest downloaded no archive"
fi
check_clean "$V_NEW" "update on newest"

# ---- update to named older version -----------------------------------------
clear_log
run_capture "$TEST_HOME/.fortis/bin/fortis" update "$V_OLD"
expect_code 0 "update to named older version"
EXPECTED=$(printf 'fortis %s -> %s\ndownloading... ok\nchecksum... ok\nupdated to %s\nchanges: %s/tag/v%s' \
    "$V_NEW" "$V_OLD" "$V_OLD" "$BASE" "$V_OLD")
expect_equal "update to older output" "$LAST_OUT" "$EXPECTED"
check_clean "$V_OLD" "update to named older version"

# ---- failing updates keep the old version ----------------------------------
clear_log
run_capture "$TEST_HOME/.fortis/bin/fortis" update 9.9.9
expect_code 1 "update to missing version"
expect_error_line "update to missing version"
expect_contains "missing version error cause" "$LAST_ERR" "404"
check_clean "$V_OLD" "update to missing version"

clear_log
run_capture "$TEST_HOME/.fortis/bin/fortis" update "$V_BADSUM"
expect_code 1 "wrong checksum"
expect_error_line "wrong checksum"
expect_contains "wrong checksum error" "$LAST_ERR" "checksum mismatch"
check_clean "$V_OLD" "wrong checksum"

clear_log
run_capture "$TEST_HOME/.fortis/bin/fortis" update "$V_CUT"
expect_code 1 "download cut in half"
expect_error_line "download cut in half"
expect_contains "cut download error" "$LAST_ERR" "cannot download"
check_clean "$V_OLD" "download cut in half"

clear_log
run_capture "$TEST_HOME/.fortis/bin/fortis" update "$V_WRONG"
expect_code 1 "archive with another version"
expect_error_line "archive with another version"
expect_contains "another version error" "$LAST_ERR" "expected 'fortis $V_WRONG'"
check_clean "$V_OLD" "archive with another version"

# ---- no right to write, simulated with a read-only bin directory -----------
chmod 555 "$TEST_HOME/.fortis/bin"
clear_log
run_capture "$TEST_HOME/.fortis/bin/fortis" update "$V_NEW"
chmod 755 "$TEST_HOME/.fortis/bin"
expect_code 1 "read-only bin directory"
expect_error_line "read-only bin directory"
check_clean "$V_OLD" "read-only bin directory"

# ---- a lock left by a killed run does not block ----------------------------
rm -rf "$TEST_HOME/.fortis/.lock"
mkdir -p "$TEST_HOME/.fortis/.lock"
printf '999999\n' > "$TEST_HOME/.fortis/.lock/pid"
clear_log
run_capture "$TEST_HOME/.fortis/bin/fortis" update "$V_OLD"
expect_code 0 "stale lock is cleared"
expect_contains "stale lock header" "$LAST_OUT" "fortis $V_OLD -> $V_OLD"
if [ -e "$TEST_HOME/.fortis/.lock" ]; then
    bad "stale lock still exists"
else
    ok "stale lock removed"
fi
check_clean "$V_OLD" "stale lock is cleared"

# ---- second run at the same time -------------------------------------------
printf '4\n' > "$SERVER_ROOT/delay"
clear_log
(
    env FORTIS_RELEASES="$BASE" "$TEST_HOME/.fortis/bin/fortis" update "$V_NEW" \
        >"$WORK/conc1.out" 2>"$WORK/conc1.err"
    printf '%s\n' "$?" > "$WORK/conc1.code"
) &
CONC_PID=$!
_i=0
while [ ! -d "$TEST_HOME/.fortis/.lock" ]; do
    _i=$((_i + 1))
    if [ "$_i" -gt 100 ]; then
        break
    fi
    sleep 0.05
done
run_capture "$TEST_HOME/.fortis/bin/fortis" update "$V_NEW"
expect_code 1 "second run at the same time"
expect_contains "second run clear message" "$LAST_ERR" "another fortis installation is running"
wait "$CONC_PID"
rm -f "$SERVER_ROOT/delay"
CONC_CODE=$(cat "$WORK/conc1.code" 2>/dev/null || printf 'missing')
if [ "$CONC_CODE" = "0" ]; then
    ok "first concurrent run finished"
else
    bad "first concurrent run exit $CONC_CODE out='$(cat "$WORK/conc1.out" 2>/dev/null)' err='$(cat "$WORK/conc1.err" 2>/dev/null)'"
fi
check_clean "$V_NEW" "second run at the same time"

# ---- FORTIS_NO_MODIFY_PATH=1 says what to add ------------------------------
SKIP_HOME="$WORK/Пробел в имени"
mkdir -p "$SKIP_HOME"
clear_log
run_capture env HOME="$SKIP_HOME" USERPROFILE="$SKIP_HOME" FORTIS_NO_MODIFY_PATH=1 \
    sh "$ROOT/install/install.sh"
expect_code 0 "FORTIS_NO_MODIFY_PATH=1"
expect_contains "skip PATH hint" "$LAST_OUT" "add this line to your shell profile:"
expect_contains "skip PATH hint names bin" "$LAST_OUT" ".fortis/bin"
if [ -e "$SKIP_HOME/.profile" ]; then
    bad "FORTIS_NO_MODIFY_PATH=1 created .profile"
else
    ok "FORTIS_NO_MODIFY_PATH=1 skipped profile"
fi
run_capture env HOME="$SKIP_HOME" "$SKIP_HOME/.fortis/bin/fortis" --version
expect_equal "skip home installed version" "$LAST_OUT" "fortis $V_NEW"
_skip_left=$(find "$SKIP_HOME/.fortis" \( -name '.tmp*' -o -name '.lock' -o -name '*.fortis-old' \) -print 2>/dev/null)
if [ -z "$_skip_left" ]; then ok "skip home has no temporary files"; else bad "skip home leftovers: $_skip_left"; fi

# ---- check, run, build with bundled LLVM, PATH and FORTIS_LLVM_BIN free ----
mkdir -p "$WORK/project" "$WORK/toolbin"
cat > "$WORK/project/prog.ft" <<'EOF'
use std::io;
main() {
    xs as List<int> = [1, 2, 3];
    total as mut int = 0;
    for x in xs {
        total += x;
    }
    io::print("{total}");
}
EOF
for _cmd in cc gcc ld as; do
    _p=$(command -v "$_cmd" 2>/dev/null || true)
    if [ -n "$_p" ]; then
        ln -s "$_p" "$WORK/toolbin/$_cmd"
    fi
done
RESTRICTED_PATH="$TEST_HOME/.fortis/bin:$WORK/toolbin"
run_capture env -u FORTIS_LLVM_BIN -u LLVM_SYS_211_PREFIX PATH="$RESTRICTED_PATH" \
    /bin/sh -c 'command -v opt || true; command -v llc || true'
expect_equal "restricted PATH has no opt or llc" "$LAST_OUT" ""
run_capture env -u FORTIS_LLVM_BIN -u LLVM_SYS_211_PREFIX PATH="$RESTRICTED_PATH" \
    "$TEST_HOME/.fortis/bin/fortis" check "$WORK/project/prog.ft"
expect_code 0 "check with bundled LLVM"
expect_equal "check output" "$LAST_OUT" "ok"
run_capture env -u FORTIS_LLVM_BIN -u LLVM_SYS_211_PREFIX PATH="$RESTRICTED_PATH" \
    "$TEST_HOME/.fortis/bin/fortis" run "$WORK/project/prog.ft"
expect_code 0 "run with bundled LLVM"
expect_equal "run output" "$LAST_OUT" "6"
run_capture env -u FORTIS_LLVM_BIN -u LLVM_SYS_211_PREFIX PATH="$RESTRICTED_PATH" \
    "$TEST_HOME/.fortis/bin/fortis" build "$WORK/project/prog.ft"
expect_code 0 "build with bundled LLVM"
run_capture "$WORK/project/prog.exe"
expect_code 0 "built program runs"
expect_equal "built program output" "$LAST_OUT" "6"
rm -f "$WORK/project/prog.exe"
run_capture env FORTIS_LLVM_BIN="$TEST_HOME/.fortis/llvm/bin" PATH="$RESTRICTED_PATH" \
    "$TEST_HOME/.fortis/bin/fortis" build "$WORK/project/prog.ft"
expect_code 0 "build with FORTIS_LLVM_BIN"
run_capture "$WORK/project/prog.exe"
expect_equal "FORTIS_LLVM_BIN built program output" "$LAST_OUT" "6"

# ---- build without a linker says what to install ---------------------------
NOCCBIN="$WORK/noccbin"
NOCC_HOME="$WORK/nocc-home"
mkdir -p "$NOCCBIN" "$NOCC_HOME"
for _cmd in uname getconf ldd head awk tr mktemp curl cat rm mkdir mv find sort sleep dirname tail grep sha256sum chmod tar gzip; do
    _p=$(command -v "$_cmd" 2>/dev/null || true)
    if [ -n "$_p" ]; then
        ln -s "$_p" "$NOCCBIN/$_cmd"
    fi
done
run_capture env -u FORTIS_CURRENT -u FORTIS_VERSION HOME="$NOCC_HOME" USERPROFILE="$NOCC_HOME" \
    FORTIS_RELEASES="$BASE" FORTIS_NO_MODIFY_PATH=1 PATH="$NOCCBIN" \
    /bin/sh "$ROOT/install/install.sh"
expect_code 0 "install without a linker"
expect_contains "no linker advice" "$LAST_OUT" "fortis build needs"
expect_contains "no linker install advice" "$LAST_OUT" "available as cc"
run_capture env HOME="$NOCC_HOME" "$NOCC_HOME/.fortis/bin/fortis" --version
expect_equal "no linker home installed" "$LAST_OUT" "fortis $V_NEW"

# ---- fortis update outside ~/.fortis refuses --------------------------------
mkdir -p "$WORK/elsewhere"
cp "$TEST_HOME/.fortis/bin/fortis" "$WORK/elsewhere/fortis"
clear_log
run_capture env HOME="$TEST_HOME" USERPROFILE="$TEST_HOME" FORTIS_RELEASES="$BASE" \
    "$WORK/elsewhere/fortis" update
expect_code 1 "update outside ~/.fortis"
expect_contains "update outside message" "$LAST_ERR" "not installed by the install script"
expect_contains "update outside names program" "$LAST_ERR" "$WORK/elsewhere/fortis"
if [ -s "$SERVER_LOG" ]; then
    bad "update outside ~/.fortis touched the network: $(cat "$SERVER_LOG")"
else
    ok "update outside ~/.fortis did not touch the network"
fi
check_clean "$V_NEW" "update outside ~/.fortis"

# ---- Ctrl+C removes temporary files ----------------------------------------
printf '4\n' > "$SERVER_ROOT/delay"
clear_log
INT_CODE=$(python3 - "$ROOT/install/install.sh" "$TEST_HOME" "$BASE" "$V_NEW" "$V_OLD" \
    "$WORK/int.out" "$WORK/int.err" <<'PY'
import os, signal, subprocess, sys, time
script, home, base, current, version, out, err = sys.argv[1:]
env = dict(os.environ, HOME=home, USERPROFILE=home, FORTIS_RELEASES=base,
           FORTIS_CURRENT=current, FORTIS_VERSION=version)
with open(out, 'w', encoding='utf-8') as stdout, open(err, 'w', encoding='utf-8') as stderr:
    proc = subprocess.Popen(['sh', script], env=env, stdout=stdout, stderr=stderr,
                            start_new_session=True)
    lock = os.path.join(home, '.fortis', '.lock')
    for _ in range(100):
        if os.path.exists(lock):
            break
        time.sleep(0.05)
    time.sleep(0.3)
    os.killpg(proc.pid, signal.SIGINT)
    try:
        code = proc.wait(timeout=10)
    except subprocess.TimeoutExpired:
        proc.kill()
        code = 124
    print(code)
PY
)
rm -f "$SERVER_ROOT/delay"
if [ "$INT_CODE" -ne 0 ]; then
    ok "Ctrl+C exits with a failure status"
else
    bad "Ctrl+C left exit code 0"
fi
check_clean "$V_NEW" "Ctrl+C leaves old version and no temporary files"

# ---- the packed release archive, when given --------------------------------
if [ -n "${FORTIS_TEST_RELEASE:-}" ]; then
    _rel=${FORTIS_TEST_RELEASE_VERSION:-}
    case "$_rel" in
        v*) _rel=${_rel#v} ;;
    esac
    if [ -z "$_rel" ]; then
        bad "FORTIS_TEST_RELEASE_VERSION is not set"
    elif [ ! -f "$FORTIS_TEST_RELEASE" ]; then
        bad "release archive not found: $FORTIS_TEST_RELEASE"
    else
        _rel_dir="$SERVER_ROOT/releases/download/v$_rel"
        mkdir -p "$_rel_dir"
        cp "$FORTIS_TEST_RELEASE" "$_rel_dir/$ARCHIVE"
        make_sums "$_rel_dir" "$ARCHIVE"
        printf '%s\n' "$_rel" > "$SERVER_ROOT/latest.txt"
        RELEASE_HOME="$WORK/release-home"
        mkdir -p "$RELEASE_HOME"
        run_capture env HOME="$RELEASE_HOME" USERPROFILE="$RELEASE_HOME" \
            FORTIS_NO_MODIFY_PATH=1 sh "$ROOT/install/install.sh"
        expect_code 0 "packed release archive installs"
        expect_contains "packed release archive header" "$LAST_OUT" "installing fortis $_rel"
        run_capture env HOME="$RELEASE_HOME" "$RELEASE_HOME/.fortis/bin/fortis" --version
        expect_equal "packed release archive version" "$LAST_OUT" "fortis $_rel"
        _rel_left=$(find "$RELEASE_HOME/.fortis" \( -name '.tmp*' -o -name '.lock' -o -name '*.fortis-old' \) -print 2>/dev/null)
        if [ -z "$_rel_left" ]; then ok "packed release archive leaves no temporary files"; else bad "packed release leftovers: $_rel_left"; fi
    fi
fi

printf 'checks: %d passed, %d failed\n' "$PASS" "$FAIL"
[ "$FAIL" -eq 0 ]
