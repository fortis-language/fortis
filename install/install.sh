#!/bin/sh
# Install fortis into ~/.fortis, or update an installed copy.
#
# The whole script is one function called on its last line: a download cut
# short defines no complete function, so nothing runs.

fortis_install() {
    DEFAULT_RELEASES="https://github.com/fortis-language/fortis/releases"
    ARCHIVE="fortis-x86_64-unknown-linux-gnu.tar.gz"
    MARKER="# added by fortis installer"
    RELEASE_BASE=""
    HOME_DIR=""
    FORTIS_DIR=""
    TMP_DIR=""
    TEMP_ERR=""
    LOCK_DIR=""
    LOCK_HELD=0
    REPLACE_ACTIVE=0
    COMMITTED=0
    CURL_PID=""
    CURRENT=""
    TARGET=""
    NEWEST=""
    PATH_NOTE=""

    die() {
        printf 'error: %s\n' "$*" >&2
        exit 1
    }

    first_line() {
        printf '%s\n' "$1" | awk 'NF { sub(/^[ \t\r]+/, ""); sub(/[ \t\r]+$/, ""); print; exit }'
    }

    valid_version() {
        case "$1" in
            ''|*[!0-9.]*) return 1 ;;
        esac
        _vv_a=${1%%.*}
        _vv_rest=${1#*.}
        [ "$_vv_rest" != "$1" ] || return 1
        _vv_b=${_vv_rest%%.*}
        _vv_c=${_vv_rest#*.}
        [ "$_vv_c" != "$_vv_rest" ] || return 1
        case "$_vv_c" in
            *.*) return 1 ;;
        esac
        [ -n "$_vv_a" ] && [ -n "$_vv_b" ] && [ -n "$_vv_c" ]
    }

    rollback_replace() {
        if [ "${REPLACE_ACTIVE:-0}" != 1 ] || [ "${COMMITTED:-0}" = 1 ]; then
            return 0
        fi
        if [ -n "${TMP_DIR:-}" ] && [ -f "$TMP_DIR/placed.list" ]; then
            while IFS= read -r _rb_rel; do
                [ -n "$_rb_rel" ] || continue
                rm -f "$FORTIS_DIR/$_rb_rel" 2>/dev/null || true
            done < "$TMP_DIR/placed.list"
        fi
        if [ -n "${TMP_DIR:-}" ] && [ -f "$TMP_DIR/backups.list" ]; then
            while IFS= read -r _rb_rel; do
                [ -n "$_rb_rel" ] || continue
                _rb_target="$FORTIS_DIR/$_rb_rel"
                _rb_backup="$_rb_target.fortis-old"
                if [ -e "$_rb_backup" ] || [ -L "$_rb_backup" ]; then
                    rm -f "$_rb_target" 2>/dev/null || true
                    mv "$_rb_backup" "$_rb_target" 2>/dev/null || true
                fi
            done < "$TMP_DIR/backups.list"
        fi
        REPLACE_ACTIVE=0
    }

    cleanup() {
        if [ -n "${CURL_PID:-}" ]; then
            kill "$CURL_PID" 2>/dev/null || true
            CURL_PID=""
        fi
        if [ "${REPLACE_ACTIVE:-0}" = 1 ] && [ "${COMMITTED:-0}" != 1 ]; then
            rollback_replace
        fi
        if [ -n "${TMP_DIR:-}" ] && [ -d "$TMP_DIR" ]; then
            rm -rf "$TMP_DIR" 2>/dev/null || true
        fi
        if [ -n "${TEMP_ERR:-}" ]; then
            rm -f "$TEMP_ERR" 2>/dev/null || true
        fi
        if [ "${LOCK_HELD:-0}" = 1 ] && [ -n "${LOCK_DIR:-}" ]; then
            rm -rf "$LOCK_DIR" 2>/dev/null || true
            LOCK_HELD=0
        fi
        :
    }

    recognize_system() {
        _sys=$(uname -s 2>/dev/null || true)
        _arch=$(uname -m 2>/dev/null || true)
        if [ "$_sys" != "Linux" ] || [ "$_arch" != "x86_64" ]; then
            die "unsupported system ${_sys:-unknown}/${_arch:-unknown}: only x86-64 Linux and x86-64 Windows are supported"
        fi
        _glibc=""
        if command -v getconf >/dev/null 2>&1; then
            _glibc=$(getconf GNU_LIBC_VERSION 2>/dev/null || true)
        fi
        if [ -z "$_glibc" ]; then
            _ldd=$(ldd --version 2>&1 | head -n 1 || true)
            case "$_ldd" in
                *GLIBC*|*glibc*|*"GNU libc"*) _glibc=$_ldd ;;
                *) die "glibc 2.35 or newer is required" ;;
            esac
        fi
        _ver=$(printf '%s' "$_glibc" | awk '{print $NF}')
        case "$_ver" in
            [0-9]*.[0-9]*) ;;
            *) die "cannot read the glibc version from '$_glibc'" ;;
        esac
        _major=${_ver%%.*}
        _rest=${_ver#*.}
        _minor=${_rest%%.*}
        case "$_major" in ''|*[!0-9]*) die "cannot read the glibc version from '$_glibc'" ;; esac
        case "$_minor" in ''|*[!0-9]*) die "cannot read the glibc version from '$_glibc'" ;; esac
        if [ "$_major" -gt 2 ] || { [ "$_major" -eq 2 ] && [ "$_minor" -ge 35 ]; }; then
            return 0
        fi
        die "glibc 2.35 or newer is required (found $_ver)"
    }

    choose_release_base() {
        _raw=${FORTIS_RELEASES:-}
        if [ -z "$_raw" ]; then
            RELEASE_BASE=$DEFAULT_RELEASES
            return 0
        fi
        case "$_raw" in
            *[![:print:]]*) die "FORTIS_RELEASES must use https, or http only for 127.0.0.1 or localhost" ;;
        esac
        while :; do
            case "$_raw" in
                */) _raw=${_raw%/} ;;
                *) break ;;
            esac
        done
        case "$_raw" in
            https://?*) RELEASE_BASE=$_raw; return 0 ;;
            http://*)
                _rest=${_raw#http://}
                _auth=${_rest%%/*}
                _ok=0
                case "$_auth" in
                    127.0.0.1|localhost) _ok=1 ;;
                    127.0.0.1:*|localhost:*)
                        _port=${_auth#*:}
                        case "$_port" in
                            ''|*[!0-9]*) _ok=0 ;;
                            *) _ok=1 ;;
                        esac
                        ;;
                esac
                if [ "$_ok" = 1 ]; then
                    RELEASE_BASE=$_raw
                    return 0
                fi
                ;;
        esac
        die "FORTIS_RELEASES must use https, or http only for 127.0.0.1 or localhost"
    }

    query_latest() {
        if [ -z "$TEMP_ERR" ]; then
            TEMP_ERR=$(mktemp "${TMPDIR:-/tmp}/fortis-install.XXXXXX") || die "cannot create a temporary file"
        fi
        : > "$TEMP_ERR" 2>/dev/null || die "cannot write $TEMP_ERR"
        if [ "${RELEASE_BASE#https://}" != "$RELEASE_BASE" ]; then
            _loc=$(curl -sS --proto '=https' --tlsv1.2 -o /dev/null -w '%{redirect_url}' "$RELEASE_BASE/latest" 2>"$TEMP_ERR")
        else
            _loc=$(curl -sS --proto '=http' -o /dev/null -w '%{redirect_url}' "$RELEASE_BASE/latest" 2>"$TEMP_ERR")
        fi
        _st=$?
        if [ "$_st" -ne 0 ]; then
            _cause=$(first_line "$(cat "$TEMP_ERR" 2>/dev/null)")
            [ -n "$_cause" ] || _cause="curl exited with status $_st"
            die "cannot read the latest version from $RELEASE_BASE/latest: $_cause"
        fi
        _loc=$(printf '%s' "$_loc" | tr -d '\r')
        [ -n "$_loc" ] || die "cannot find the latest version: $RELEASE_BASE/latest did not redirect"
        _tag=${_loc##*/}
        _tag=${_tag%%\?*}
        case "$_tag" in
            v*) _tag=${_tag#v} ;;
        esac
        valid_version "$_tag" || die "unexpected release address: $_loc"
        NEWEST=$_tag
    }

    acquire_lock() {
        mkdir -p "$FORTIS_DIR" 2>/dev/null || die "cannot create $FORTIS_DIR"
        LOCK_DIR="$FORTIS_DIR/.lock"
        _tries=0
        while :; do
            if mkdir "$LOCK_DIR" 2>/dev/null; then
                LOCK_HELD=1
                if ! printf '%s\n' "$$" > "$LOCK_DIR/pid" 2>/dev/null; then
                    rm -rf "$LOCK_DIR" 2>/dev/null || true
                    LOCK_HELD=0
                    die "cannot write the lock file in $LOCK_DIR"
                fi
                return 0
            fi
            if [ -f "$LOCK_DIR/pid" ]; then
                _other=$(cat "$LOCK_DIR/pid" 2>/dev/null || true)
                if [ -n "$_other" ]; then
                    if kill -0 "$_other" 2>/dev/null; then
                        if [ -n "$(find "$LOCK_DIR" -mmin +60 2>/dev/null)" ]; then
                            rm -rf "$LOCK_DIR" 2>/dev/null || true
                            continue
                        fi
                        die "another fortis installation is running (pid $_other); try again when it ends"
                    fi
                    rm -rf "$LOCK_DIR" 2>/dev/null || true
                    continue
                fi
            fi
            _tries=$((_tries + 1))
            if [ "$_tries" -ge 5 ]; then
                rm -rf "$LOCK_DIR" 2>/dev/null || true
                _tries=0
            fi
            sleep 1
        done
    }

    download_file() {
        _url=$1
        _dest=$2
        _err="$TMP_DIR/curl.err"
        : > "$_err" 2>/dev/null || die "cannot write in $TMP_DIR"
        case "$_url" in
            https://*)
                curl -fsSL --proto '=https' --tlsv1.2 -o "$_dest" "$_url" > "$_err" 2>&1 &
                ;;
            http://*)
                curl -fsSL --proto '=http' -o "$_dest" "$_url" > "$_err" 2>&1 &
                ;;
            *)
                die "unsupported address $_url"
                ;;
        esac
        CURL_PID=$!
        wait "$CURL_PID"
        _st=$?
        CURL_PID=""
        if [ "$_st" -ne 0 ]; then
            _cause=$(first_line "$(cat "$_err" 2>/dev/null)")
            [ -n "$_cause" ] || _cause="curl exited with status $_st"
            die "cannot download $_url: $_cause"
        fi
    }

    replace_files() {
        _unpack=$1
        (cd "$_unpack" && find . -type f -print) > "$TMP_DIR/raw.list" 2>/dev/null \
            || die "cannot list the files in the archive"
        sort "$TMP_DIR/raw.list" > "$TMP_DIR/files.list" 2>/dev/null \
            || die "cannot sort the archive file list"
        : > "$TMP_DIR/placed.list" || die "cannot write in $TMP_DIR"
        : > "$TMP_DIR/backups.list" || die "cannot write in $TMP_DIR"
        REPLACE_ACTIVE=1
        COMMITTED=0
        while IFS= read -r _rel; do
            _rel=${_rel#./}
            [ -n "$_rel" ] || continue
            _target="$FORTIS_DIR/$_rel"
            _backup="$_target.fortis-old"
            _dir=$(dirname "$_target")
            mkdir -p "$_dir" 2>/dev/null || die "cannot create $_dir"
            if [ -e "$_backup" ] || [ -L "$_backup" ]; then
                if [ -e "$_target" ] || [ -L "$_target" ]; then
                    rm -f "$_backup" 2>/dev/null || die "cannot remove $_backup"
                else
                    mv "$_backup" "$_target" 2>/dev/null || die "cannot restore $_target"
                fi
            fi
            if [ -e "$_target" ] || [ -L "$_target" ]; then
                printf '%s\n' "$_rel" >> "$TMP_DIR/backups.list" \
                    || die "cannot record the replacement of $_target"
                mv "$_target" "$_backup" 2>/dev/null \
                    || die "cannot move $_target aside"
            fi
            printf '%s\n' "$_rel" >> "$TMP_DIR/placed.list" \
                || die "cannot record the placement of $_target"
            mv "$_unpack/$_rel" "$_target" 2>/dev/null \
                || die "cannot put $_target in place"
        done < "$TMP_DIR/files.list"
    }

    commit_replace() {
        COMMITTED=1
        REPLACE_ACTIVE=0
        if [ -f "$TMP_DIR/backups.list" ]; then
            while IFS= read -r _rel; do
                [ -n "$_rel" ] || continue
                rm -f "$FORTIS_DIR/$_rel.fortis-old" 2>/dev/null || true
            done < "$TMP_DIR/backups.list"
        fi
    }

    add_path_line() {
        _file=$1
        _text=$2
        if [ -f "$_file" ] && grep -Fq "$MARKER" "$_file" 2>/dev/null; then
            return 0
        fi
        _adir=$(dirname "$_file")
        [ -d "$_adir" ] || die "cannot write to $_file: folder is missing"
        [ -w "$_adir" ] || die "cannot write to $_file"
        if [ -e "$_file" ]; then
            [ -f "$_file" ] || die "cannot write to $_file: not a regular file"
            [ -w "$_file" ] || die "cannot write to $_file"
            if [ -s "$_file" ] && [ -n "$(tail -c 1 "$_file" 2>/dev/null)" ]; then
                printf '\n' >> "$_file" 2>/dev/null || die "cannot write to $_file"
            fi
        fi
        printf '%s\n' "$_text" >> "$_file" 2>/dev/null || die "cannot write to $_file"
    }

    modify_path() {
        if [ "${FORTIS_NO_MODIFY_PATH:-}" = "1" ]; then
            PATH_NOTE="add this line to your shell profile: export PATH=\"$FORTIS_DIR/bin:\$PATH\""
            return 0
        fi
        _line="export PATH=\"\$HOME/.fortis/bin:\$PATH\" $MARKER"
        add_path_line "$HOME_DIR/.profile" "$_line"
        if [ -e "$HOME_DIR/.bashrc" ]; then
            add_path_line "$HOME_DIR/.bashrc" "$_line"
        fi
        if [ -e "$HOME_DIR/.zshrc" ]; then
            add_path_line "$HOME_DIR/.zshrc" "$_line"
        fi
        if [ -d "$HOME_DIR/.config/fish" ]; then
            mkdir -p "$HOME_DIR/.config/fish/conf.d" 2>/dev/null \
                || die "cannot create $HOME_DIR/.config/fish/conf.d"
            add_path_line "$HOME_DIR/.config/fish/conf.d/fortis.fish" \
                "fish_add_path \"\$HOME/.fortis/bin\" $MARKER"
        fi
    }

    check_linker() {
        if command -v cc >/dev/null 2>&1; then
            return 0
        fi
        printf 'fortis build needs a C compiler available as cc; install one, for example with: sudo apt install gcc\n'
    }

    trap cleanup EXIT
    trap 'exit 130' INT
    trap 'exit 143' TERM
    trap 'exit 129' HUP

    recognize_system
    [ -n "${HOME:-}" ] || die "HOME is not set"
    HOME_DIR=${HOME%/}
    [ -n "$HOME_DIR" ] || HOME_DIR=/
    choose_release_base

    CURRENT=${FORTIS_CURRENT:-}
    if [ -n "${FORTIS_VERSION:-}" ]; then
        valid_version "$FORTIS_VERSION" || die "FORTIS_VERSION is not a version (X.Y.Z): $FORTIS_VERSION"
        TARGET=$FORTIS_VERSION
    else
        command -v curl >/dev/null 2>&1 || die "curl is not installed"
        query_latest
        if [ -n "$CURRENT" ] && [ "$CURRENT" = "$NEWEST" ]; then
            printf 'fortis %s is the latest version\n' "$CURRENT"
            return 0
        fi
        TARGET=$NEWEST
    fi

    command -v curl >/dev/null 2>&1 || die "curl is not installed"
    command -v tar >/dev/null 2>&1 || die "tar is not installed"
    command -v sha256sum >/dev/null 2>&1 || die "sha256sum is not installed"

    if [ -n "$CURRENT" ]; then
        printf 'fortis %s -> %s\n' "$CURRENT" "$TARGET"
    else
        printf 'installing fortis %s\n' "$TARGET"
    fi

    FORTIS_DIR="$HOME_DIR/.fortis"
    acquire_lock
    TMP_DIR="$FORTIS_DIR/.tmp.$$"
    _tries=0
    while ! mkdir "$TMP_DIR" 2>/dev/null; do
        _tries=$((_tries + 1))
        [ "$_tries" -lt 100 ] || die "cannot create a temporary folder in $FORTIS_DIR"
        TMP_DIR="$FORTIS_DIR/.tmp.$$.$_tries"
    done

    _download_base="$RELEASE_BASE/download/v$TARGET"
    download_file "$_download_base/$ARCHIVE" "$TMP_DIR/$ARCHIVE"
    download_file "$_download_base/SHA256SUMS" "$TMP_DIR/SHA256SUMS"
    printf 'downloading... ok\n'

    _expected=$(awk -v name="$ARCHIVE" '
        { f=$2; sub(/\r$/, "", f); sub(/^\*/, "", f); if (f == name) { print $1; exit } }
    ' "$TMP_DIR/SHA256SUMS" 2>/dev/null)
    _expected=$(printf '%s' "$_expected" | tr -d '\r' | tr 'A-F' 'a-f')
    printf '%s' "$_expected" | grep -Eq '^[0-9a-f]{64}$' \
        || die "SHA256SUMS has no checksum for $ARCHIVE"
    _sumout=$(sha256sum "$TMP_DIR/$ARCHIVE" 2>/dev/null) \
        || die "cannot compute the checksum of $ARCHIVE"
    _actual=${_sumout%% *}
    _actual=$(printf '%s' "$_actual" | tr 'A-F' 'a-f')
    [ "$_actual" = "$_expected" ] || die "checksum mismatch for $ARCHIVE"
    printf 'checksum... ok\n'

    _unpack="$TMP_DIR/unpack"
    mkdir -p "$_unpack" 2>/dev/null || die "cannot create $_unpack"
    _tar_msg=$(tar -xzf "$TMP_DIR/$ARCHIVE" -C "$_unpack" 2>&1)
    _st=$?
    if [ "$_st" -ne 0 ]; then
        _cause=$(first_line "$_tar_msg")
        [ -n "$_cause" ] || _cause="tar exited with status $_st"
        die "cannot unpack $ARCHIVE: $_cause"
    fi
    for _need in bin/fortis llvm/bin/opt llvm/bin/llc; do
        [ -f "$_unpack/$_need" ] || die "the archive has no $_need"
    done
    chmod 755 "$_unpack/bin/fortis" 2>/dev/null || die "cannot make the new fortis executable"
    chmod 755 "$_unpack/llvm/bin/opt" "$_unpack/llvm/bin/llc" 2>/dev/null \
        || die "cannot make the LLVM tools executable"

    _version_msg=$("$_unpack/bin/fortis" --version 2>&1)
    _st=$?
    if [ "$_st" -ne 0 ]; then
        _cause=$(first_line "$_version_msg")
        [ -n "$_cause" ] || _cause="it exited with status $_st"
        die "the new fortis cannot run: $_cause"
    fi
    _version_text=$(printf '%s' "$_version_msg" | tr -d '\r')
    [ "$_version_text" = "fortis $TARGET" ] \
        || die "the archive contains '$_version_text', expected 'fortis $TARGET'"

    replace_files "$_unpack"
    modify_path
    commit_replace

    printf 'updated to %s\n' "$TARGET"
    printf 'changes: %s/tag/v%s\n' "$RELEASE_BASE" "$TARGET"
    if [ -n "$PATH_NOTE" ]; then
        printf '%s\n' "$PATH_NOTE"
    fi
    check_linker
    return 0
}

fortis_install
