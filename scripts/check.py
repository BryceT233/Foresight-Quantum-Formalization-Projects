"""Run the CI checks and optionally check local Lean regressions."""

import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def run(command):
    print("+ " + " ".join(command), flush=True)
    return subprocess.call(command, cwd=ROOT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--local", action="store_true", help="also run all .lean files under FQFPTest/"
    )
    args = parser.parse_args()
    commands = [
        [sys.executable, "tools/shor/baseline.py", "--check-only"],
        ["lake", "build", "FQFP"],
        ["lake", "exe", "runLinter"],
        ["lake", "exe", "lint-style"],
        # Compiles scripts/Integrity.lean before checking the independent statements.
        ["lake", "env", sys.executable, "tools/trotterzoo/check.py"],
    ]
    for command in commands:
        result = run(command)
        if result:
            return result

    if args.local:
        tests = sorted((ROOT / "FQFPTest").rglob("*.lean"))
        if not tests:
            parser.error("no local Lean tests found under FQFPTest/")
        failed = []
        for path in tests:
            name = path.relative_to(ROOT).as_posix()
            if run(["lake", "env", "lean", name]):
                failed.append(name)
        print(f"Local regressions: {len(tests)} checked, {len(failed)} failed.")
        if failed:
            print(*failed, sep="\n", file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
