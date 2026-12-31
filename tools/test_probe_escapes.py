"""Character-by-character unescaping of probe directive strings."""
import unittest

from probes import directives, unescape


class ProbeEscapes(unittest.TestCase):
    def test_escape_pairs_are_consumed_once(self):
        for src, expected in [
            (r"\\n\\t\\r", r"\n\t\r"),
            (r'\\\"', '\\"'), (r"\n\r\t", "\n\r\t"),
            (r"\q", r"\q"), ("tail\\", "tail\\"),
        ]:
            with self.subTest(src=src):
                self.assertEqual(unescape(src), expected)


class ProbeDirectives(unittest.TestCase):
    def test_quoted_output_is_exact(self):
        spec, _ = directives('//@ stdout: "right\\n"')
        self.assertEqual(spec["stdout"], [("exact", "right\n")])
        self.assertEqual(spec["bad"], [])

    def test_stdin_uses_the_same_escapes(self):
        spec, _ = directives(r'//@ stdin: "\\n"')
        self.assertEqual(spec["stdin"].encode("utf-8"), bytes([92, 110]))
        self.assertEqual(spec["bad"], [])

    def test_unknown_output_form_is_rejected(self):
        for key in ("stdout", "stderr"):
            for value in ('contains "x" extra', "plain", "contains x"):
                with self.subTest(key=key, value=value):
                    spec, _ = directives("//@ %s: %s" % (key, value))
                    self.assertTrue(spec["bad"])
