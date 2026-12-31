#!/usr/bin/env python3
"""Reproduce the source, proof and Comparator checks.

    python3 scripts/check.py
    python3 scripts/check.py --audit
    python3 scripts/check.py --full
    python3 scripts/check.py --original

The source and proof checks use the project tree and the pinned Lake packages.
"""

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "proof-audit.json"
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}
CONFIG = ("comparator.json", "lean-toolchain", "lake-manifest.json", "lakefile.toml")
LIBS = ("Solution", "Challenge")
ORIGINAL = tuple("UniformSkoda.Original.theorem_" + name for name in (
    "1_1", "2_9", "2_9_local", "2_9_reference", "2_9_uniform",
    "1_3", "1_3_uniform", "1_3_parameter", "1_3_baseChange", "3_1",
    "1_4", "1_4_uniform", "1_4_parameter", "1_4_baseChange",
    "1_4_independent", "1_4_changeMetric", "1_4_charts",
    "2_9_direct", "1_3_direct", "1_4_direct",
))
# The direct theorems use the underlying slice estimates without going
# through the separately stated Lemma 2.6. Export both lemmas explicitly.
REPLAY_TARGETS = (
    "UniformSkoda.Snc.lemma_2_6_by_parts",
    "UniformSkoda.Snc.lemma_2_6_direct",
    *ORIGINAL,
)
PARALLEL = {
    name: name + "_direct"
    for name in ("UniformSkoda.Original.theorem_2_9", "UniformSkoda.Paper.theorem_1_3",
                 "UniformSkoda.Original.theorem_1_3", "UniformSkoda.Original.theorem_1_4")
}

TOKEN = re.compile(r'--[^\n]*|/-|"(?:[^"\\]|\\.)*"')
BLOCK = re.compile("/-|-/")
IMPORT = re.compile(r"^(?:(?:public|meta|private|all)\s+)*import\s+(?:all\s+)?([\w.']+)", re.M)
FLAG = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|ofReduceNat|skipKernelTC)\b")
HOLE = re.compile(r":=\s*by\s+sorry\b")


def require(cond, message):
    if not cond:
        raise SystemExit(message)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def run(*cmd, **options):
    print("+", *cmd, flush=True)
    result = subprocess.run(cmd, cwd=ROOT, text=True, **options)
    if result.returncode and result.stdout:
        print(result.stdout, file=sys.stderr)
    result.check_returncode()
    return result.stdout


def code(text):
    """Skip ordinary strings, line comments and nested block comments."""
    chunks, offset = [], 0
    while m := TOKEN.search(text, offset):
        chunks.append(text[offset:m.start()])
        offset = m.end()
        if m[0] == "/-":
            depth = 1
            while depth:
                mark = BLOCK.search(text, offset)
                require(mark, "Unterminated comment")
                depth += 1 if mark[0] == "/-" else -1
                offset = mark.end()
        chunks.append(" " + "\n" * text.count("\n", m.start(), offset))
    return "".join(chunks) + text[offset:]


def lean_files():
    result = {}
    dirs = [ROOT]
    while dirs:
        for p in dirs.pop().iterdir():
            if p.name in {".git", ".lake", ".local-review", ".aws", ".codex", ".agents", "__pycache__"}:
                continue
            require(not p.is_symlink(), f"Unexpected symlink {p}")
            if p.is_dir():
                dirs.append(p)
            elif p.suffix == ".lean":
                rel = p.relative_to(ROOT)
                name = str(rel.with_suffix("")).removeprefix("vendor/").replace("/", ".")
                require(name not in result, f"Duplicate module {name}")
                result[name] = rel
    return result


def fingerprint(files):
    """Hash the bytes and repository-relative path of each proof or build input."""
    manifest = []
    for path in sorted([*files.values(), *map(Path, CONFIG)]):
        digest = hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
        manifest.append(f"{digest}  {path.as_posix()}\n")
    return hashlib.sha256("".join(manifest).encode()).hexdigest()


def challenge(text, deps, targets):
    size = len((ROOT / "Challenge.lean").read_bytes())
    lines = len(text.splitlines())
    require(lines <= 1000 and size <= 100 * 1024, "Challenge exceeds 1000 lines or 100 KiB")
    require(deps and all(x.startswith("Mathlib.") for x in deps), "Unexpected Challenge import")
    print(f"Challenge   {lines} lines, {size} bytes, {len(deps)} direct Mathlib imports")
    if lines > 300 or size > 32 * 1024:
        print("Note   Challenge exceeds the 300-line or 32-KiB review target")
    text = text.replace("@[expose] public noncomputable section", "section")
    holes, scopes = [], []
    split = r"(?m)(?=^(?:theorem |namespace |section\b|end\b))"
    for block in re.split(split, text):
        if ns := re.match(r"namespace ([\w.']+)", block):
            scopes.append(ns[1])
        elif block.startswith("section"):
            scopes.append("")
        elif block.startswith("end"):
            require(scopes, "Unmatched end in Challenge")
            scopes.pop()
        if "sorry" in block:
            header = re.match(r"theorem ([\w.']+)\b", block)
            require(header and len(HOLE.findall(block)) == 1, "Unexpected Challenge hole")
            holes.append(".".join([s for s in scopes if s] + [header[1]]))
    require(not scopes, "Unclosed section in Challenge")
    require(Counter(holes) == Counter(targets), "Challenge holes differ from Comparator targets")
    return HOLE.sub("", text)


def comparator_config():
    config = json.loads(read("comparator.json"))
    require(set(config) == {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
            and config["challenge_module"] == "Challenge" and config["solution_module"] == "Solution",
            "Unexpected Comparator configuration")
    require(Counter(config["permitted_axioms"]) == Counter(ALLOWED), "Unexpected axiom list")
    targets = config["theorem_names"]
    require(isinstance(targets, list) and targets
            and all(isinstance(n, str) and re.fullmatch(r"UniformSkoda(?:\.[\w']+)+", n) for n in targets)
            and len(set(targets)) == len(targets), "Expected distinct Comparator targets")
    return config


def inspect():
    targets = comparator_config()["theorem_names"]
    files, imports, counts = lean_files(), {}, {}
    for mod, path in sorted(files.items()):
        raw = read(path)
        counts[mod] = len(raw.splitlines())
        require(counts[mod] < 2000, f"File at or over 2000 lines {path}")
        text = code(raw)
        require(re.match(r"\s*module\b", text), f"Missing module header {path}")
        imports[mod] = IMPORT.findall(text)
        if mod == "Challenge":
            text = challenge(text, imports[mod], targets)
        if bad := FLAG.search(text):
            line = text.count("\n", 0, bad.start()) + 1
            raise SystemExit(f"{path} line {line}   forbidden token {bad[0]}")
    todo, seen = ["Solution"], set()
    while todo:
        mod = todo.pop()
        if mod not in seen:
            seen.add(mod)
            todo.extend(dep for dep in imports[mod] if dep in files)
    require("Challenge" not in seen and not any(m.startswith("scripts.") for m in seen),
            "Invalid Solution import")
    require("UniformSkoda" in seen and "Audit" not in seen, "Unexpected import closure for Solution")
    orphan = sorted(set(files) - seen - {"Challenge", "Audit", "scripts.ProofCheck", "scripts.Statements"})
    require(not orphan, f"Unreachable local modules {orphan}")
    print(f"Lean   {len(files)} files, {len(seen)} local modules reached from Solution")
    for vendor in (False, True):
        group = [counts[m] for m, path in files.items() if (path.parts[0] == "vendor") == vendor]
        print("Vendor" if vendor else "Project", f"  {len(group)} files, {sum(group)} lines,",
              f"max {max(group)}, at least 1000 lines {sum(v >= 1000 for v in group)}")
    tested = re.findall(r"^#print axioms ([\w.']+)$", read("Audit.lean"), re.M)
    required = set(targets) | set(REPLAY_TARGETS)
    require(len(tested) == len(set(tested)), "Duplicate axiom check")
    require(required <= set(tested), f"Missing axiom checks {required - set(tested)}")
    roots = proof_checks()
    require(required <= set(roots), f"Missing proof checks {required - set(roots)}")
    require(set(PARALLEL) | set(PARALLEL.values()) <= set(roots),
            "Missing dependency check for parallel proofs")
    pairs = re.findall(r"^\s*sameStatement env \x60([\w.']+) \x60([\w.']+)$",
                       read("scripts/ProofCheck.lean"), re.M)
    require(pairs == list(PARALLEL.items()), "Unexpected parallel theorem comparisons")
    require(set(roots) <= set(tested), f"Missing axiom checks for audit roots {set(roots) - set(tested)}")
    print(f"Targets   {len(targets)} compared theorems, {len(ORIGINAL)} outer theorems, "
          f"{len(tested)} axiom reports and {len(roots)} dependency checks")
    return files, targets, tested


def proof_checks():
    roots = re.findall(r"^\s*check edges env \x60([\w.']+)", read("scripts/ProofCheck.lean"), re.M)
    require(len(roots) == len(set(roots)), "Duplicate proof audit")
    return roots


def check_objects(files):
    base = ROOT / ".lake/build/lib/lean"
    for mod in files:
        if mod != "Audit" and not mod.startswith("scripts."):
            path = base / (mod.replace(".", "/") + ".olean")
            require(path.is_file(), f"Missing build product for {mod}")
    print("All local Lake modules have build products")


def proof_summary(log, files):
    """Cross-check the module count, root selection and the comparison of elaborated types."""
    matches = re.findall(r"^(\d+) files, (\d+) roots, (\d+) reachable declarations$", log, re.M)
    require(len(matches) == 1, "Missing proof closure summary")
    count, roots, names = map(int, matches[0])
    modules = set(files) - {"Challenge", "Audit", "scripts.ProofCheck", "scripts.Statements"}
    require(count == len(modules) and count <= roots <= names, "Unexpected proof closure size")
    pairs = re.findall(r"^Identical types for (\S+) and (\S+)$", log, re.M)
    require(pairs == list(PARALLEL.items()), "Missing identical-type check")
    return {"modules": count, "local_declarations": roots, "reachable": names}


def audit(files, goals, tested, refresh):
    before = fingerprint(files)
    run("lake", "build", *LIBS)
    check_objects(files)
    run(sys.executable, "scripts/sources.py", "--packages")
    lean = ("lake", "env", "lean", "-j1", "-DElab.async=false")
    run(*lean, "--run", "scripts/Statements.lean")
    output = run(*lean, "Audit.lean", stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    records = {}
    for name, raw in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
        values = {x.strip() for x in raw.split(",") if x.strip()}
        require(values <= ALLOWED, f"Unexpected axioms {values - ALLOWED} in {name}")
        require(name not in records, f"Duplicate axiom report for {name}")
        records[name] = sorted(values)
    for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
        records[name] = []
    require(set(records) == set(tested), f"Missing or extra axiom reports {set(tested) ^ records.keys()}")
    print(f"Lean   {len(records)} individual axiom reports checked")
    log = run(*lean, "--run", "scripts/ProofCheck.lean", stdout=subprocess.PIPE)
    summary = proof_summary(log, files)
    checks = {}
    for line in log.splitlines():
        if not line.startswith("checked "):
            print(line)
            continue
        step = json.loads(line.removeprefix("checked "))
        name = step.pop("name")
        require(name not in checks, f"Duplicate proof result {name}")
        require(name not in step["required"], f"Reflexive dependency for {name}")
        require(len(step["required"]) < step["body_local_count"] <= step["count"],
                f"Invalid local implementation count for {name}")
        checks[name] = step
        print(name, "  ", step["count"], "reachable declarations")
    require(list(checks) == proof_checks(), "Incomplete proof checks")
    require("Proof dependencies checked." in log, "Missing audit completion message")
    print(sum(len(r["required"]) for r in checks.values()), "nontrivial local body paths and",
          sum(len(r["excluded"]) for r in checks.values()), "full-closure exclusions checked")
    require(before == fingerprint(lean_files()), "Proof or build input changed during verification")
    packages = json.loads(read("lake-manifest.json"))["packages"]
    data = {
        "toolchain": read("lean-toolchain").strip(),
        "packages": {p["name"]: p["rev"] for p in sorted(packages, key=lambda p: p["name"])},
        "sources_sha256": before, "permitted_axioms": sorted(ALLOWED),
        "comparator_targets": goals,
        "closure": summary, "identical_types": PARALLEL,
        "theorems": {name: records[name] for name in tested},
        "outer_theorems": list(ORIGINAL), "proof_checks": checks,
    }
    if refresh:
        with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
            out = Path(tmp) / REPORT.name
            out.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
            out.replace(REPORT)
        print("Wrote proof-audit.json")
    else:
        require(json.loads(read(REPORT)) == data, "Audit differs from proof-audit.json")
        print("Reproduced proof-audit.json")


def replay_original(export):
    """Check the named export with the Lean default kernel."""
    run("lake", "check", "--from-export", str(export))


def check_original():
    """Replay both proofs of Lemma 2.6 and the Original theorems together."""
    before = fingerprint(lean_files())
    print("Input SHA-256", before)
    run("lake", "build", "Solution")
    # The quotient primitives must be supplied together when selecting declarations.
    cmd = ["lake", "env", "leanexport", "Solution", "--",
           "Quot", "Quot.mk", "Quot.lift", "Quot.ind", *REPLAY_TARGETS]
    with tempfile.TemporaryDirectory(prefix="check-original-", dir=ROOT / ".lake") as folder:
        export = Path(folder) / "Original.ndjson"
        print("+", *cmd, ">", export, flush=True)
        with export.open("wb") as stream:
            subprocess.run(cmd, cwd=ROOT, stdout=stream, check=True)
        run(sys.executable, "scripts/artifacts.py", "--outer-export", str(export))
        replay_original(export)
    require(before == fingerprint(lean_files()), "Inputs changed during the joint replay")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--audit", action="store_true", help="rebuild and reproduce proof-audit.json")
    modes.add_argument("--full", action="store_true", help="also run Comparator with Lean's default kernel only")
    modes.add_argument("--refresh", action="store_true", help="regenerate proof-audit.json after review")
    modes.add_argument("--original", action="store_true",
                       help="replay both proofs of Lemma 2.6 and all Original theorems in one Lean kernel run")
    args = parser.parse_args()
    build = any(vars(args).values())
    if build and os.environ.get("UNIFORMSKODA_GUARDED") != "1":
        sys.exit(subprocess.call([sys.executable, str(ROOT / "scripts/limited.py"),
                                  "--rss-gib", "12", "--reserve-gib", "3",
                                  sys.executable, str(Path(__file__).resolve()), *sys.argv[1:]], cwd=ROOT))
    run(sys.executable, "scripts/sources.py")
    files, goals, tested = inspect()
    if args.original:
        check_original()
    elif build:
        audit(files, goals, tested, args.refresh)
        if args.full:
            run(sys.executable, "scripts/compare.py")
    elif REPORT.is_file():
        require(fingerprint(files) == json.loads(read(REPORT))["sources_sha256"],
                "Inputs changed since proof-audit.json")
        print("Source fingerprint matches proof-audit.json")


if __name__ == "__main__":
    main()
