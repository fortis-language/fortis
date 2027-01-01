#!/usr/bin/env python3
"""Pack the compiler, its runtime, and the LLVM tools into a release archive.

The archive holds bin/ (fortis and its runtime archive), llvm/bin/ (opt, llc,
and any libraries they need beside them), and the licences of Fortis and
LLVM. The output depends only on the input files: fixed order and times.
"""

import argparse
import gzip
import hashlib
import io
import os
from pathlib import Path
import shutil
import stat
import struct
import sys
import tarfile
import zipfile

ROOT = Path(__file__).resolve().parent.parent

WINDOWS_ARCHIVE = "fortis-x86_64-pc-windows-msvc.zip"
LINUX_ARCHIVE = "fortis-x86_64-unknown-linux-gnu.tar.gz"
ZIP_TIME = (1980, 1, 1, 0, 0, 0)
FIXED_TIME = 0
FIXED_USER = "root"
FIXED_GROUP = "root"


class Refusal(Exception):
    pass


# ---------------------------------------------------------------- PE imports

SYSTEM_DLLS = {
    "advapi32.dll", "bcrypt.dll", "comctl32.dll", "comdlg32.dll", "crypt32.dll",
    "dbghelp.dll", "dwmapi.dll", "gdi32.dll", "imm32.dll", "kernel32.dll",
    "kernelbase.dll", "msvcrt.dll", "ntdll.dll", "ole32.dll", "oleaut32.dll",
    "psapi.dll", "rpcrt4.dll", "secur32.dll", "shell32.dll", "shlwapi.dll",
    "synchronization.dll", "ucrtbase.dll", "user32.dll", "userenv.dll",
    "uxtheme.dll", "version.dll", "wldap32.dll", "winmm.dll", "ws2_32.dll",
}


def is_system_dll(name):
    lower = name.lower()
    return (
        lower in SYSTEM_DLLS
        or lower.startswith("api-ms-win-")
        or lower.startswith("ext-ms-win-")
    )


def pe_imports(path):
    data = Path(path).read_bytes()
    if len(data) < 0x40 or data[:2] != b"MZ":
        raise Refusal(f"{path}: not a Windows executable")
    pe = struct.unpack_from("<I", data, 0x3C)[0]
    if data[pe:pe + 4] != b"PE\0\0":
        raise Refusal(f"{path}: not a Windows executable")
    coff = pe + 4
    machine, sections, _stamp, _sym, _nsym, opt_size, _chars = struct.unpack_from(
        "<HHIIIHH", data, coff
    )
    if machine != 0x8664:
        raise Refusal(f"{path}: not an x86-64 Windows executable")
    opt = coff + 20
    magic = struct.unpack_from("<H", data, opt)[0]
    if magic == 0x20B:
        dirs_at = opt + 112
        count_at = opt + 108
    elif magic == 0x10B:
        dirs_at = opt + 96
        count_at = opt + 92
    else:
        raise Refusal(f"{path}: unknown optional header magic")
    count = struct.unpack_from("<I", data, count_at)[0]
    directories = []
    for i in range(min(count, 16)):
        rva, size = struct.unpack_from("<II", data, dirs_at + i * 8)
        directories.append((rva, size))
    sec_at = opt + opt_size
    table = []
    for i in range(sections):
        base = sec_at + i * 40
        vsize, va, rsize, raw = struct.unpack_from("<IIII", data, base + 8)
        table.append((va, max(vsize, rsize), raw))

    def read_rva(rva):
        if rva == 0:
            return None
        for va, size, raw in table:
            if va <= rva < va + size:
                off = raw + (rva - va)
                if off < len(data):
                    return off
        return None

    def string_at(rva):
        off = read_rva(rva)
        if off is None:
            return None
        end = data.find(b"\0", off)
        if end < 0:
            end = len(data)
        return data[off:end].decode("ascii", "replace")

    names = []
    if len(directories) > 1:
        rva, _size = directories[1]
        off = read_rva(rva)
        while off is not None and off + 20 <= len(data):
            fields = struct.unpack_from("<IIIII", data, off)
            if not any(fields):
                break
            name = string_at(fields[3])
            if name:
                names.append(name)
            off += 20
    if len(directories) > 13:
        rva, _size = directories[13]
        off = read_rva(rva)
        while off is not None and off + 32 <= len(data):
            fields = struct.unpack_from("<IIIIIIII", data, off)
            if not any(fields):
                break
            name = string_at(fields[1])
            if name:
                names.append(name)
            off += 32
    return names


# ---------------------------------------------------------------- ELF analysis

PLAIN_LIBRARIES = {
    "libc.so.6", "libm.so.6", "libdl.so.2", "librt.so.1", "libpthread.so.0",
    "libutil.so.1", "libgcc_s.so.1", "libz.so.1", "libresolv.so.2",
    "ld-linux-x86-64.so.2", "ld-linux.so.2",
}

SHT_DYNAMIC = 6
SHT_GNU_VERNEED = 0x6FFFFFFE


def cstr(blob, offset):
    end = blob.find(b"\0", offset)
    if end < 0:
        end = len(blob)
    return blob[offset:end].decode("ascii", "replace")


def elf_info(path):
    data = Path(path).read_bytes()
    if len(data) < 64 or data[:4] != b"\x7fELF":
        raise Refusal(f"{path}: not an ELF file")
    if data[4] != 2 or data[5] != 1:
        raise Refusal(f"{path}: not a 64-bit little-endian ELF file")
    machine = struct.unpack_from("<H", data, 18)[0]
    if machine != 62:
        raise Refusal(f"{path}: not an x86-64 ELF file")
    shoff = struct.unpack_from("<Q", data, 0x28)[0]
    shentsize = struct.unpack_from("<H", data, 0x3A)[0]
    shnum = struct.unpack_from("<H", data, 0x3C)[0]
    sections = []
    for i in range(shnum):
        at = shoff + i * shentsize
        if at + 64 > len(data):
            break
        fields = struct.unpack_from("<IIQQQQIIQQ", data, at)
        sections.append({
            "type": fields[1], "offset": fields[4], "size": fields[5],
            "link": fields[6], "entsize": fields[9],
        })
    needed = []
    versions = []
    for sec in sections:
        link = sec["link"]
        if sec["type"] == SHT_DYNAMIC:
            str_sec = sections[link] if link < len(sections) else None
            if str_sec is None:
                raise Refusal(f"{path}: dynamic string table is missing")
            dynstr = data[str_sec["offset"]:str_sec["offset"] + str_sec["size"]]
            step = sec["entsize"] or 16
            at = sec["offset"]
            end = at + sec["size"]
            while at + 16 <= end:
                tag, val = struct.unpack_from("<qQ", data, at)
                if tag == 0:
                    break
                if tag == 1:
                    needed.append(cstr(dynstr, val))
                at += step
        elif sec["type"] == SHT_GNU_VERNEED:
            str_sec = sections[link] if link < len(sections) else None
            if str_sec is None:
                continue
            dynstr = data[str_sec["offset"]:str_sec["offset"] + str_sec["size"]]
            at = sec["offset"]
            end = at + sec["size"]
            while at + 16 <= end:
                vn_version, vn_cnt, vn_file, vn_aux, vn_next = struct.unpack_from("<HHIII", data, at)
                aux = at + vn_aux
                for _ in range(vn_cnt):
                    if aux + 16 > len(data):
                        break
                    _hash, _flags, _other, name_off, next_aux = struct.unpack_from("<IHHII", data, aux)
                    versions.append(cstr(dynstr, name_off))
                    if next_aux == 0:
                        break
                    aux += next_aux
                if vn_next == 0:
                    break
                at += vn_next
    return needed, versions


def glibc_too_new(versions):
    newest = None
    for name in versions:
        if not name.startswith("GLIBC_"):
            continue
        rest = name[len("GLIBC_"):]
        parts = rest.split(".")
        if len(parts) < 2 or not all(p.isdigit() for p in parts[:2]):
            continue
        pair = (int(parts[0]), int(parts[1]))
        if pair > (2, 35):
            if newest is None or pair > newest:
                newest = pair
    return newest


def check_linux_binary(path, role, llvm_dirs, bundled):
    needed, versions = elf_info(path)
    too_new = glibc_too_new(versions)
    if too_new is not None:
        raise Refusal(
            f"{role} needs GLIBC {too_new[0]}.{too_new[1]} (newer than 2.35); build it on an older system"
        )
    for name in needed:
        if name in PLAIN_LIBRARIES:
            continue
        if role == "fortis":
            raise Refusal(f"fortis needs {name}, which is not present on a plain system")
        if name in bundled:
            continue
        found = find_llvm_library(name, llvm_dirs)
        if found is None:
            raise Refusal(
                f"{role} needs {name}, which is not present on a plain system and was not found in the LLVM folder"
            )
        bundled[name] = found


def find_llvm_library(name, llvm_dirs):
    for directory in llvm_dirs:
        for sub in ("lib", "lib64", "bin", ""):
            candidate = directory / sub / name if sub else directory / name
            if candidate.is_file():
                return candidate.resolve()
    return None


def find_llvm_dll(name, llvm_dirs):
    lower = name.lower()
    for directory in llvm_dirs:
        for sub in ("bin", "lib", ""):
            folder = directory / sub if sub else directory
            if not folder.is_dir():
                continue
            for entry in sorted(folder.iterdir()):
                if entry.is_file() and entry.name.lower() == lower:
                    return entry.resolve()
    return None


# ---------------------------------------------------------------- archive

class Entry:
    def __init__(self, name, source, mode, content=None):
        self.name = name
        self.source = source
        self.mode = mode
        self.content = content

    def read(self):
        if self.content is not None:
            return self.content
        return self.source.read_bytes()


def archive_entries(args, windows, bundled_files):
    fortis = Path(args.fortis)
    runtime = Path(args.runtime)
    llvm = Path(args.llvm)
    if not fortis.is_file():
        raise Refusal(f"fortis executable not found: {fortis}")
    if not runtime.is_file():
        raise Refusal(f"runtime library not found: {runtime}")
    entries = []
    if windows:
        bad = [
            name for name in pe_imports(fortis)
            if name.lower() in ("vcruntime140.dll", "vcruntime140_1.dll", "msvcp140.dll")
        ]
        if bad:
            raise Refusal(
                f"fortis.exe needs {bad[0]}; build it with -C target-feature=+crt-static"
            )
        entries.append(Entry("bin/fortis.exe", fortis, 0o755))
        entries.append(Entry("bin/fortis_runtime.lib", runtime, 0o644))
        for tool in ("opt", "llc"):
            source = find_tool(llvm, tool + ".exe")
            entries.append(Entry(f"llvm/bin/{tool}.exe", source, 0o755))
    else:
        check_linux_binary(fortis, "fortis", [], bundled_files)
        entries.append(Entry("bin/fortis", fortis, 0o755))
        entries.append(Entry("bin/libfortis_runtime.a", runtime, 0o644))
        for tool in ("opt", "llc"):
            source = find_tool(llvm, tool)
            check_linux_binary(source, tool, llvm_library_dirs(llvm), bundled_files)
            entries.append(Entry(f"llvm/bin/{tool}", source, 0o755))
    for name, source in sorted(bundled_files.items()):
        entries.append(Entry(f"llvm/bin/{name}", source, 0o755))
    for license_name in ("LICENSE-APACHE", "LICENSE-MIT", "COPYRIGHT"):
        source = ROOT / license_name
        if not source.is_file():
            raise Refusal(f"licence file not found: {source}")
        entries.append(Entry(license_name, source, 0o644))
    # LLVM archives carry only a notice; the full text is kept in the repository.
    entries.append(Entry("LLVM-LICENSE.TXT", ROOT / "install" / "LLVM-LICENSE.TXT", 0o644))
    entries.sort(key=lambda entry: entry.name)
    return entries


def find_tool(llvm, filename):
    for candidate in (llvm / "bin" / filename, llvm / filename):
        if candidate.is_file():
            return candidate
    raise Refusal(f"{filename} not found in {llvm}/bin")


def llvm_library_dirs(llvm):
    return [llvm]


def bundled_dlls(llvm, tools):
    found = {}
    queue = []
    for tool in tools:
        queue.extend((name, tool.name) for name in pe_imports(tool))
    while queue:
        name, owner = queue.pop(0)
        if is_system_dll(name):
            continue
        key = name.lower()
        if key in found:
            continue
        path = find_llvm_dll(name, [llvm])
        if path is None:
            raise Refusal(
                f"{owner} needs {name}, which is not a Windows system library and was not found in the LLVM folder"
            )
        found[key] = path
        queue.extend((more, path.name) for more in pe_imports(path))
    return {path.name: path for path in found.values()}


def write_zip(entries, path):
    with zipfile.ZipFile(path, "w", compression=zipfile.ZIP_DEFLATED) as zf:
        for entry in entries:
            info = zipfile.ZipInfo(entry.name, ZIP_TIME)
            info.create_system = 0 if os.name == "nt" else 3
            info.external_attr = (stat.S_IFREG | entry.mode) << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            data = entry.read()
            zf.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)


def write_tar_gz(entries, path):
    dirs = sorted({str(Path(e.name).parent).replace("\\", "/") for e in entries if "/" in e.name})
    all_dirs = set()
    for directory in dirs:
        parts = directory.split("/")
        for i in range(1, len(parts) + 1):
            all_dirs.add("/".join(parts[:i]))
    items = []
    for directory in sorted(all_dirs):
        item = tarfile.TarInfo(directory)
        item.type = tarfile.DIRTYPE
        item.mode = 0o755
        item.mtime = FIXED_TIME
        item.uid = 0
        item.gid = 0
        item.uname = FIXED_USER
        item.gname = FIXED_GROUP
        items.append((directory, item, None))
    for entry in entries:
        item = tarfile.TarInfo(entry.name)
        item.type = tarfile.REGTYPE
        item.mode = entry.mode
        item.mtime = FIXED_TIME
        item.uid = 0
        item.gid = 0
        item.uname = FIXED_USER
        item.gname = FIXED_GROUP
        data = entry.read()
        item.size = len(data)
        items.append((entry.name, item, data))
    items.sort(key=lambda triple: triple[0])
    with open(path, "wb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, compresslevel=9, mtime=FIXED_TIME) as gz:
            with tarfile.open(fileobj=gz, mode="w", format=tarfile.USTAR_FORMAT) as tf:
                for _name, item, data in items:
                    if data is None:
                        tf.addfile(item)
                    else:
                        tf.addfile(item, io.BytesIO(data))


def update_sums(out_dir, archive_path):
    digest = hashlib.sha256(archive_path.read_bytes()).hexdigest()
    sums = out_dir / "SHA256SUMS"
    lines = {}
    if sums.is_file():
        for line in sums.read_text(encoding="utf-8").splitlines():
            parts = line.split(None, 1)
            if len(parts) == 2:
                lines[parts[1].strip()] = parts[0].strip()
    lines[archive_path.name] = digest
    body = "".join(f"{lines[name]}  {name}\n" for name in sorted(lines))
    with open(sums, "w", encoding="utf-8", newline="\n") as handle:
        handle.write(body)
    return digest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fortis", required=True, help="built fortis executable")
    parser.add_argument("--runtime", required=True, help="built runtime library")
    parser.add_argument("--llvm", required=True, help="folder with LLVM 21.1 tools")
    parser.add_argument("--out", default="dist", help="output folder (default: dist)")
    args = parser.parse_args()

    if sys.platform.startswith("win"):
        windows = True
        archive_name = WINDOWS_ARCHIVE
    elif sys.platform.startswith("linux"):
        windows = False
        archive_name = LINUX_ARCHIVE
    else:
        print("error: only Windows and Linux are supported", file=sys.stderr)
        return 1

    out_dir = Path(args.out)
    try:
        out_dir.mkdir(parents=True, exist_ok=True)
        llvm = Path(args.llvm)
        bundled = {}
        if windows:
            tools = [find_tool(llvm, name + ".exe") for name in ("opt", "llc")]
            entries = archive_entries(args, True, bundled_dlls(llvm, tools))
        else:
            tools = [find_tool(llvm, name) for name in ("opt", "llc")]
            for tool in tools:
                check_linux_binary(tool, tool.name, llvm_library_dirs(llvm), bundled)
            entries = archive_entries(args, False, bundled)
        target = out_dir / archive_name
        if windows:
            write_zip(entries, target)
        else:
            write_tar_gz(entries, target)
        digest = update_sums(out_dir, target)
    except Refusal as why:
        print(f"error: {why}", file=sys.stderr)
        return 1
    print(f"{target} {digest}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
