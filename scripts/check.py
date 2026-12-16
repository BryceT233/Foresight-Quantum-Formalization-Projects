"""Build the library, run both linters, audit axioms and check public interfaces."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def main():
    commands = [
        [sys.executable, "tools/shor/baseline.py", "--check-only"],
        ["lake", "build", "FQFP"],
        ["lake", "exe", "runLinter"],
        ["lake", "exe", "lint-style"],
        ["lake", "env", "lean", "FQFPTest/Integrity.lean"],
        ["lake", "env", "lean", "FQFPTest/QuantumInformation.lean"],
        ["lake", "env", "lean", "FQFPTest/Interfaces.lean"],
        ["lake", "env", "lean", "FQFPTest/Optimization.lean"],
        ["lake", "env", "lean", "FQFPTest/SuzukiPrefactor.lean"],
    ]
    for command in commands:
        print("+ " + " ".join(command), flush=True)
        result = subprocess.call(command, cwd=ROOT)
        if result:
            return result
    return 0


if __name__ == "__main__":
    sys.exit(main())
