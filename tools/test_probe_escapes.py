"""Character-by-character unescaping of stdout and stderr expectations."""
import unittest

from probes import unescape


class ProbeEscapes(unittest.TestCase):
    def test_escape_pairs_are_consumed_once(self):
        for src, expected in [
            (r"\\n\\t\\r", r"\n\t\r"),
            (r'\\\"', '\\"'), (r"\n\r\t", "\n\r\t"),
            (r"\q", r"\q"), ("tail\\", "tail\\"),
        ]:
            with self.subTest(src=src):
                self.assertEqual(unescape(src), expected)
