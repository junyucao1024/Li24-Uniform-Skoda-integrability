#!/usr/bin/env python3
"""Compare the configured statements using only Lean's default kernel."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile

import check


def main():
    check.require(len(sys.argv) == 1, "This command takes no options")
    config = check.comparator_config()
    # Use the validated snapshot, without any optional kernel settings.
    lake = check.ROOT / ".lake"
    lake.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="compare-", dir=lake) as folder:
        path = Path(folder) / "comparator.json"
        path.write_text(json.dumps(config), encoding="utf-8")
        subprocess.run(["lake", "comparator", "--config", str(path)], cwd=check.ROOT, check=True)


if __name__ == "__main__":
    main()
