#!/usr/bin/env python3
"""Local release server for the installer tests: 127.0.0.1 only."""

import argparse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import threading
import time
import urllib.parse


class Server(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = True


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        pass

    def do_HEAD(self):
        self.serve(True)

    def do_GET(self):
        self.serve(False)

    def record(self, status):
        with self.server.log_lock:
            with open(self.server.log_file, "a", encoding="utf-8") as handle:
                handle.write(f"{self.command} {self.path} {status}\n")

    def send_bytes(self, status, data, head=False):
        self.record(status)
        self.send_response(status)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Content-Type", "application/octet-stream")
        self.end_headers()
        if not head:
            try:
                self.wfile.write(data)
            except (BrokenPipeError, ConnectionResetError):
                pass

    def serve(self, head):
        root = self.server.root
        path = urllib.parse.urlsplit(self.path).path
        if path == "/latest":
            latest = root / "latest.txt"
            if not latest.is_file():
                self.send_bytes(404, b"no latest version\n", head)
                return
            version = latest.read_text(encoding="utf-8").strip()
            port = self.server.server_address[1]
            location = f"http://127.0.0.1:{port}/tag/v{version}"
            self.record(302)
            self.send_response(302)
            self.send_header("Location", location)
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        rel = path.lstrip("/")
        if rel.startswith("latest/download/"):
            file = root / "releases" / "latest" / "download" / rel[len("latest/download/"):]
        elif rel.startswith("download/"):
            file = root / "releases" / rel
        else:
            self.send_bytes(404, b"not found\n", head)
            return
        if not file.is_file():
            self.send_bytes(404, b"not found\n", head)
            return
        parts = rel.split("/")
        archive = any(rel.endswith(ext) for ext in (".zip", ".tar.gz"))
        truncate = False
        if archive and len(parts) >= 2 and parts[0] == "download":
            version = parts[1][1:] if parts[1].startswith("v") else parts[1]
            truncate = (root / ("truncate-" + version)).exists()
        delay_file = root / "delay"
        if archive and delay_file.is_file():
            try:
                time.sleep(float(delay_file.read_text(encoding="utf-8").strip() or "4"))
            except ValueError:
                time.sleep(4)
        data = file.read_bytes()
        if head:
            self.send_bytes(200, data, True)
            return
        if truncate:
            self.record(200)
            self.send_response(200)
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Content-Type", "application/octet-stream")
            self.end_headers()
            try:
                self.wfile.write(data[:max(1, len(data) // 2)])
                self.wfile.flush()
            except (BrokenPipeError, ConnectionResetError):
                pass
            self.close_connection = True
            try:
                self.connection.close()
            except OSError:
                pass
            return
        self.send_bytes(200, data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", required=True)
    parser.add_argument("--port-file", required=True)
    parser.add_argument("--log", required=True)
    args = parser.parse_args()
    root = Path(args.root)
    root.mkdir(parents=True, exist_ok=True)
    server = Server(("127.0.0.1", 0), Handler)
    server.root = root
    server.log_file = args.log
    server.log_lock = threading.Lock()
    Path(args.log).parent.mkdir(parents=True, exist_ok=True)
    Path(args.log).write_text("", encoding="utf-8")
    port = server.server_address[1]
    Path(args.port_file).write_text(str(port), encoding="utf-8")
    try:
        server.serve_forever(poll_interval=0.1)
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
