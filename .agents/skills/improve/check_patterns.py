#!/usr/bin/env python3
"""Read-only Lean style hints. Exit 0 for no matches, 1 for matches, 2 for errors."""

import argparse
import re
import sys
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Finding:
    file: str
    line: int
    pattern: str
    message: str


# Preserve old filter names for existing callers. No rule authorizes an automatic edit.
FORMAT = {"long-line", "consecutive-blanks"}
MESSAGES = {
    "consecutive-blanks": "Check spacing between declarations.",
    "duplicate-open": "Check whether the earlier open is still in scope.",
    "push_neg→push-Not": "Check whether push Not works here.",
    "grind-symm": "Test whether grind still closes the goal without .symm.",
    "rw+exact→rwa": "Consider rwa if the term is an available assumption.",
    "by-exact": "Check whether a direct term preserves elaboration.",
    "consecutive-rw": "Check whether both rewrites apply to the same goal.",
    "simp+simpa": "Check whether simpa alone suffices.",
    "have+exact": "Consider returning the term directly.",
}


def code_lines(lines):
    """Mask nested comments, strings and quoted identifiers without joining tokens."""
    depth = 0
    closing = ""
    for line in lines:
        chars = list(line)
        i = 0
        while i < len(line):
            start = i
            if closing:
                if line.startswith(closing, i):
                    i += len(closing)
                    closing = ""
                elif closing == '"' and line[i] == "\\":
                    i = min(len(line), i + 2)
                else:
                    i += 1
            elif line.startswith("/-", i):
                depth += 1
                i += 2
            elif depth:
                if line.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            elif line.startswith("--", i):
                del chars[i:]
                break
            elif line[i] == "«":
                closing = "»"
                i += 1
            elif line[i] == '"':
                closing = '"'
                i += 1
            elif line.startswith(("r#", 'r"'), i) and (raw := re.match(r'r(#*)"', line[i:])):
                closing = '"' + raw[1]
                i += len(raw[0])
            elif line.startswith("'\"'", i):
                i += 3
            else:
                i += 1
                continue
            chars[start:i] = " " * (i - start)
        yield "".join(chars).rstrip()


def analyze_file(path: Path) -> list[Finding]:
    lines = path.read_text(encoding="utf-8-sig").splitlines()
    code = list(code_lines(lines))
    findings = []
    opens = set()
    for i, line in enumerate(lines):
        def hint(pattern):
            findings.append(Finding(str(path), i + 1, pattern, MESSAGES[pattern]))

        if len(line) > 100:
            findings.append(Finding(str(path), i + 1, "long-line",
                                    f"{len(line)} codepoints. Check lint-style."))
        if not line.strip() and i and not lines[i - 1].strip():
            if i == 1 or lines[i - 2].strip():
                hint("consecutive-blanks")

        s = code[i].lstrip()
        if not s:
            continue
        if re.match(r"(?:section|namespace|end|noncomputable section)\b", s):
            opens.clear()
        if re.fullmatch(r"open\s+(?:scoped\s+)?[\w.]+", s) and s != "open scoped":
            if s in opens:
                hint("duplicate-open")
            opens.add(s)

        following = code[i + 1] if i + 1 < len(code) else ""
        nxt = following.lstrip()
        aligned = len(code[i]) - len(s) == len(following) - len(nxt)
        if re.match(r"push_neg\b", s):
            hint("push_neg→push-Not")
        if re.search(r"\bgrind\s*\[.*\.symm\b", s):
            hint("grind-symm")
        if re.search(r":=\s*by\s+exact\s", s) or (
            s.endswith(":= by") and nxt.startswith("exact ")
        ):
            hint("by-exact")
        if re.fullmatch(r"rw\s*\[.+\]\s*;\s*exact\s+\w+", s) or (
            aligned and re.fullmatch(r"rw\s*\[.+\]", s) and re.fullmatch(r"exact\s+\w+", nxt)
        ):
            hint("rw+exact→rwa")
        if aligned and re.fullmatch(r"rw\s*\[.+\]", s) and re.fullmatch(r"rw\s*\[.+\]", nxt):
            hint("consecutive-rw")
        if re.match(r"simp\b.*;\s*simpa\b", s) or (
            aligned and re.match(r"simp\b", s) and re.match(r"simpa\b", nxt)
        ):
            hint("simp+simpa")
        have = re.match(r"have\s+(\w+)\s*:=", s)
        if aligned and have and nxt == f"exact {have[1]}":
            hint("have+exact")
    return findings


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, help="Lean file or directory")
    parser.add_argument("-r", "--recursive", action="store_true")
    parser.add_argument("-p", "--pattern", action="append", choices=sorted(FORMAT | MESSAGES.keys()))
    parser.add_argument("--auto-only", action="store_true",
                        help="Legacy filter for whitespace and length hints only. No edits.")
    args = parser.parse_args()
    path = args.path
    total = 0
    try:
        if path.is_file() and path.suffix == ".lean":
            files = [path]
        elif path.is_dir():
            files = sorted(p for p in path.glob("**/*.lean" if args.recursive else "*.lean")
                           if p.is_file())
        else:
            parser.error(f"Expected a Lean file or directory: {path}")
        if not files:
            parser.error(f"No .lean files found in {path}")
        for file in files:
            for finding in analyze_file(file):
                if args.pattern and finding.pattern not in args.pattern:
                    continue
                if args.auto_only and finding.pattern not in FORMAT:
                    continue
                print(f"{finding.file}:{finding.line}: [HINT] [{finding.pattern}] {finding.message}")
                total += 1
    except (OSError, UnicodeError) as error:
        parser.error(str(error))
    print(f"{total} hint(s) across {len(files)} file(s). Verify in Lean before editing.")
    return int(total > 0)


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="backslashreplace")
    sys.exit(main())
