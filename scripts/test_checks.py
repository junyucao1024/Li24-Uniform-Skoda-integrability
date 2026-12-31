#!/usr/bin/env python3
"""Small negative controls for the static checks. Only a temporary copy is edited."""

from contextlib import contextmanager, redirect_stdout
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

import check
import compare


@contextmanager
def replace_once(path, before, after):
    original = path.read_text(encoding="utf-8")
    check.require(before in original, f"Missing test fixture in {path}")
    try:
        path.write_text(original.replace(before, after, 1), encoding="utf-8")
        yield
    finally:
        path.write_text(original, encoding="utf-8")


def inspect_failure():
    try:
        with redirect_stdout(io.StringIO()):
            check.inspect()
    except SystemExit as exc:
        return str(exc)
    return ""


def source_failure():
    run = subprocess.run([sys.executable, "scripts/sources.py"], cwd=check.ROOT, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return run.stdout if run.returncode else ""


def run_cases(folder):
    solution = "public import UniformSkoda"
    tests = [
        ("Solution.lean", solution, solution + "\nimport Challenge", "Invalid Solution import"),
        ("Solution.lean", solution, solution + "\nsorry", "forbidden token"),
        ("Solution.lean", solution, solution + "\n" * 2001, "2000 lines"),
        ("Challenge.lean", "public import Mathlib.Analysis.RCLike.Lemmas",
         "public import UniformSkoda", "Unexpected Challenge import"),
        ("Solution.lean", solution, solution + "\nset_option debug.skipKernelTC true", "forbidden token"),
        ("Challenge.lean", " by sorry", " by exact rfl", "Challenge holes"),
        ("Challenge.lean", "namespace MongeAmpere", "namespace Elsewhere", "Challenge holes"),
        ("Audit.lean", "#print axioms UniformSkoda.Original.theorem_1_4_charts", "", "Missing axiom checks"),
        ("Audit.lean", "#print axioms UniformSkoda.Snc.lemma_2_6_by_parts", "", "Missing axiom checks"),
        ("Audit.lean", "#print axioms UniformSkoda.Snc.lemma_2_6_direct", "", "Missing axiom checks"),
        ("scripts/ProofCheck.lean", "sameStatement env `UniformSkoda.Original.theorem_1_3 ",
         "sameStatement env `UniformSkoda.Original.theorem_1_4 ", "parallel theorem comparisons"),
        ("comparator.json", "Classical.choice", "sorryAx", "axiom list"),
        ("comparator.json", '"challenge_module":', '"external_kernels": {}, "challenge_module":',
         "Unexpected Comparator configuration"),
        ("comparator.json", '"challenge_module":', '"enable_nanoda": false, "challenge_module":',
         "Unexpected Comparator configuration"),
    ]
    sources = [
        ("LICENSE", "Junyu Cao", "Someone else", "Unexpected attribution"),
        ("NOTICE", "UniformSkoda", "Other", "Unexpected attribution"),
        ("vendor-licenses/palomar-template/LICENSE", "Copyright", "Changed", "digest changed"),
        ("vendor/Comparator/Assembly.lean", "module", "module ", "Changed port"),
        ("vendor/Desingularization/SemistableReduction/StrictSemistability/KnudsenMumfordWaterman.lean",
         "module", "module ", "Adapted source hashes differ"),
        ("vendor-licenses/kmw/SOURCE.txt", "Knudsen", "Knudsen ", "digest changed"),
        ("vendor-licenses/calabiyau/LICENSE", "Copyright", "Changed", "digest changed"),
        ("vendor-licenses/stacks/LICENSE", "Copyright", "Changed", "digest changed"),
        ("vendor-licenses/lake/SOURCE.txt", "Cli  ", "Cli-old  ", "Lake revision list mismatch"),
        ("vendor-licenses/ports.json", "OAI/", "FauxOAI/", "Adapted source hashes differ"),
        ("vendor/PshLines/BallRotation.lean", "module", "module ", "Adapted source hashes differ"),
    ]
    for cases, failure in ((tests, inspect_failure), (sources, source_failure)):
        check.require(not failure(), "Unmodified copy did not pass")
        for path, old, new, reason in cases:
            with replace_once(folder / path, old, new):
                msg = failure()
                check.require(reason in msg, f"Expected {reason} for {path}, got {msg}")
                print("Detected", reason, "in", path)

    seen = []

    def capture(args, **kwargs):
        config = json.loads(Path(args[-1]).read_text(encoding="utf-8"))
        seen.append((args[:-1], config, kwargs))

    with patch.object(sys, "argv", ["scripts/compare.py"]), \
            patch.object(compare.subprocess, "run", side_effect=capture):
        compare.main()
    expected = (["lake", "comparator", "--config"], check.comparator_config(),
                {"cwd": folder, "check": True})
    check.require(seen == [expected], "Unexpected Comparator invocation")
    print("Verified default-only Comparator invocation without starting a checker")
    with redirect_stdout(io.StringIO()), patch.object(check, "run") as run, \
            patch.object(check.subprocess, "run") as export:
        check.check_original()
    export.assert_called_once()
    target_file = export.call_args.kwargs["stdout"].name
    expected = ["lake", "env", "leanexport", "Solution", "--",
                "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
                "UniformSkoda.Snc.lemma_2_6_by_parts", "UniformSkoda.Snc.lemma_2_6_direct",
                *check.ORIGINAL]
    check.require(export.call_args.args == (expected,), "Expected both proofs in a single export")
    check.require([call.args for call in run.call_args_list] == [
        ("lake", "build", "Solution"),
        (sys.executable, "scripts/artifacts.py", "--outer-export", target_file),
        ("lake", "check", "--from-export", target_file),
    ], "Expected a single default-kernel replay of the inspected file")
    print("Verified joint export and default-only replay invocation without starting a checker")


def main():
    root = check.ROOT
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for src in ("UniformSkoda", "vendor", "vendor-licenses", "scripts"):
            shutil.copytree(root / src, folder / src, ignore=shutil.ignore_patterns("__pycache__"))
        for src in (*check.CONFIG, "LICENSE", "NOTICE", "Audit.lean", "Challenge.lean", "UniformSkoda.lean", "Solution.lean"):
            shutil.copyfile(root / src, folder / src)
        try:
            check.ROOT = folder
            run_cases(folder)
        finally:
            check.ROOT = root


if __name__ == "__main__":
    main()
