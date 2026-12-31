#!/usr/bin/env python3
"""Verify provenance records, downstream source hashes and locked Lake packages."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LIC = ROOT / "vendor-licenses"
VENDOR = ROOT / "vendor"
DIGEST = re.compile(r"[a-f0-9]{64}")
KMW_REVISION = "35194a3ea0eb25d45fab281b61c0c5dab68ecfb7"
NOTICES = ("palomar-template", "hironaka", "stacks", "calabiyau", "pshd-lean", "openai-math")


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(test, message):
    if not test:
        raise SystemExit(message)


def verify_port(source, spec, ports):
    changed = 0
    for path, info in spec.items():
        require(DIGEST.fullmatch(info["sha256"]) and isinstance(info["changed"], bool),
                f"Malformed {source} record {path}")
        actual = digest(VENDOR / path)
        require((actual != info["sha256"]) == info["changed"], f"Wrong change marker {path}")
        if info["changed"]:
            require((VENDOR / path).read_bytes().startswith(b"-- Adapted to Lean and Mathlib 4.37.1"),
                    f"Missing adaptation notice {path}")
            ports["vendor/" + path] = actual
            changed += 1
    print(f"{source}   {len(spec)-changed} unchanged, {changed} adapted")


def check_local():
    require((VENDOR / "Desingularization").is_dir(),
            "Missing vendored triangulation sources in vendor/Desingularization")
    for name, sha in (
        ("LICENSE", "e80de44a7a089b951554cc4771dbef89ea8f667ec954e44d0a47abb79e6bd1ee"),
        ("NOTICE", "f295cd103de59ce23acd83169446cdd7b284233f3bf1c49b5ac17f7ffdc2929c"),
    ):
        require(digest(ROOT / name) == sha, f"Unexpected attribution in {name}")
    for folder in NOTICES:
        for path in ("SOURCE.txt", "LICENSE"):
            require((LIC / folder / path).is_file(), f"Missing {path} in {folder}")
    require((LIC / "calabiyau/NOTICE").is_file(), "Missing Calabi–Yau notice")
    for dep in ("differential-geometry", "DeGiorgi"):
        folder = LIC / "calabiyau/licenses" / dep
        require((folder / "LICENSE").is_file() and (folder / "SOURCE.txt").is_file(),
                f"Missing {dep} notice")
    ports, paths = {}, set()
    require((LIC / "kmw/SOURCE.txt").is_file(), "Missing KMW source and permission notice")
    for source in ("hironaka", "stacks", "kmw"):
        inventory = read(LIC / source / "upstream.json")
        require(paths.isdisjoint(inventory), f"Duplicate record in {source}")
        paths.update(inventory)
        verify_port(source, inventory, ports)
    record = read(LIC / "calabiyau/sources.json")
    counts = Counter()
    for path, info in record["files"].items():
        require(path not in paths and info["source"] == "calabiyau", f"Bad Calabi–Yau path {path}")
        paths.add(path)
        require(DIGEST.fullmatch(info["sha256"]), f"Malformed digest at {path}")
        for ref in [info, *info.get("extracted_from", [])]:
            require(ref["source"] in record["roots"] and ref["path"].endswith(".lean"),
                    f"Malformed provenance at {path}")
        actual = digest(VENDOR / path)
        require(actual == info.get("modified_sha256", info["sha256"]), f"Changed port {path}")
        counts[actual == info["sha256"]] += 1
    analysis = read(LIC / "upstream.json")["modules"]
    for name, sha in analysis.items():
        path = name.replace(".", "/") + ".lean"
        require(name.startswith(("PshLines.", "OAI.")) and path not in paths,
                f"Unexpected analysis module {name}")
        require(DIGEST.fullmatch(sha), f"Malformed digest for {name}")
        paths.add(path)
        ports["vendor/" + path] = digest(VENDOR / path)
    require(paths == {p.relative_to(VENDOR).as_posix() for p in VENDOR.rglob("*.lean")},
            "Vendor source inventory mismatch")
    print("CalabiYau and Assembly  ", counts[True], "unchanged,", counts[False], "adapted")
    require(ports == read(LIC / "ports.json"), "Adapted source hashes differ from ports.json")
    require((LIC / "lake/SOURCE.txt").read_text() == lake_sources(), "Lake revision list mismatch")
    require(read(LIC / "notices.json") == notice_hashes(), "Provenance or license digest changed")
    print(f"Verified {len(paths)} vendor modules including {len(analysis)} analysis ports and all notices")


def notice_hashes():
    return {p.relative_to(LIC).as_posix(): digest(p) for p in sorted(LIC.rglob("*"))
            if p.is_file() and p != LIC / "notices.json"}


def check_kmw(root):
    files = read(LIC / "kmw/upstream.json")
    rev = KMW_REVISION
    head = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True)
    require(head.strip() == rev, "Unexpected triangulation revision")
    for name, rec in files.items():
        require(digest(root / name) == rec["sha256"], f"Different triangulation input {name}")
    print(f"Verified {len(files)} triangulation input files at {rev}")


def check_packages():
    packages = read(ROOT / "lake-manifest.json")["packages"]
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    if toolchain != "leanprover/lean4:v4.37.1":
        raise SystemExit(f"Unexpected project toolchain {toolchain}")
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    if not version.startswith("Lean (version 4.37.1,"):
        raise SystemExit(f"Wrong Lean release {version}")
    for package in packages:
        path = ROOT / ".lake/packages" / package["name"]
        git = ["git", "-C", path]
        head = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
        changed = subprocess.check_output([*git, "status", "--porcelain", "-uno"])
        if head != package["rev"] or changed or not (path / "LICENSE").is_file():
            raise SystemExit(f"Unexpected checkout or missing license in {path}")
        if package["name"] == "mathlib":
            pinned = subprocess.check_output([*git, "show", head + ":lean-toolchain"], text=True)
            if pinned.strip() != toolchain:
                raise SystemExit("Mathlib and project toolchain differ")
        for name in ("Challenge", "Solution"):
            if (path / name).exists() or (path / (name + ".lean")).exists():
                raise SystemExit(f"Possible module collision {path}/{name}")
    print(version.strip())
    print(f"{len(packages)} pinned Lake checkouts and licenses checked")


def lake_sources():
    packages = sorted(read(ROOT / "lake-manifest.json")["packages"], key=lambda x: x["name"])
    text = ["Lake dependencies pinned in lake-manifest.json",
            "Each dependency is fetched by Lake. Its license is in the linked source tree.", ""]
    for pkg in packages:
        link = f"{pkg['url'].removesuffix('.git')}/tree/{pkg['rev']}"
        text.append(f"{pkg['name']}  {link}")
    return "\n".join(text) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kmw", type=Path, help="Check original triangulation sources")
    parser.add_argument("--packages", action="store_true", help="Check local Lake revisions and licenses")
    args = parser.parse_args()
    check_local()
    if args.kmw:
        check_kmw(args.kmw)
    if args.packages:
        check_packages()


if __name__ == "__main__":
    main()
