"""run the canonical speedrunpapi analyzer with zero duplicated runtime or fallback."""
from __future__ import annotations

import os
import shutil
import subprocess
import sys
from importlib import resources
from pathlib import Path


def _canonical_entry() -> Path | None:
    repo_bin = Path(__file__).resolve().parents[3] / "bin" / "speedrunpapi.mjs"
    if repo_bin.is_file():
        return repo_bin
    return None


def main() -> int:
    node = shutil.which("node")
    if not node:
        print("speedrunpapi requires node 20 or later on PATH.", file=sys.stderr)
        return 127
    env = os.environ.copy()
    env.setdefault("COLONY_PYTHON", sys.executable)
    direct = _canonical_entry()
    if direct is not None:
        return subprocess.run([node, str(direct), *sys.argv[1:]], env=env, check=False).returncode
    bundled = resources.files("speedrunpapi").joinpath("speedrunpapi.mjs")
    with resources.as_file(bundled) as file_path:
        return subprocess.run([node, str(file_path), *sys.argv[1:]], env=env, check=False).returncode


if __name__ == "__main__":
    raise SystemExit(main())
