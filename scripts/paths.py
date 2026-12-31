#!/usr/bin/env python3
"""Make a referee index from the local proof edges in the compiled solution."""

from collections import deque
from pathlib import Path
import argparse
import json
import os
import subprocess
import sys
import tempfile

import check

# Keep this a read-only probe. Its import and edge functions are the ones
# used in ProofCheck.lean. The restricted graph below is only for display.
PROBE = r'''module
import Lean
import Lake.Check.Util

open Lean

/-- Read the implementation alone. Skip domains of binders, let types,
unused let values and forall expressions. Keep application arguments,
including any implicit arguments supplied by the elaborator. -/
private def valueEdges (info : ConstantInfo) : Array Name := Id.run do
  let some value := info.value? (allowOpaque := true) | return #[]
  let mut seen : Std.HashSet Expr := {}
  let mut names : Std.HashSet Name := {}
  let mut todo := [value]
  while let e :: rest := todo do
    todo := rest
    if seen.contains e then continue
    seen := seen.insert e
    match e with
    | .const nm _ => names := names.insert nm
    | .lam _ _ b _ | .mdata _ b | .proj _ _ b => todo := b :: todo
    | .letE _ _ v b _ =>
      if b.hasLooseBVar 0 then todo := v :: todo
      todo := b :: todo
    | .app f a => todo := f :: a :: todo
    | _ => pure ()
  return names.toArray

private def readProofEdges (env : Environment) (roots : List String) : IO Unit := do
  let mut todo := roots.map String.toName
  let mut seen : Std.HashSet Name := {}
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless [`UniformSkoda, `OAI, `PshLines, `CalabiYau, `Comparator, `Hironaka, `Desingularization, `StacksCore, `StacksFrontier].any (·.isPrefixOf m) do continue
    let some info := env.find? n | throw <| IO.userError s!"Missing {n}"
    let (_, edges) := (Lake.Check.runForUsedConsts (m := StateM (List Name)) info
      fun dep => modify (dep :: ·)).run []
    let range := declRangeExt.find? (level := .exported) env n <|>
      declRangeExt.find? (level := .server) env n
    let line := (range.map (·.selectionRange.pos.line)).getD 0
    IO.println <| Json.compress <| Json.arr #[toJson n.toString, toJson m.toString,
      toJson line, toJson (edges.map Name.toString), toJson ((valueEdges info).map Name.toString)]
    todo := edges ++ todo

public def main (roots : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Solution }] {} (level := .private)
  readProofEdges env roots
'''
FILES = {"UniformSkoda":"","OAI":"vendor/","PshLines":"vendor/","CalabiYau":"vendor/","Comparator":"vendor/","Hironaka":"vendor/","Desingularization":"vendor/","StacksCore":"vendor/","StacksFrontier":"vendor/"}


def audit_specs():
    data = json.loads(check.read(check.REPORT))
    check.require(data["sources_sha256"] == check.fingerprint(check.lean_files()), "Stale input hash")
    checks = data["proof_checks"]
    check.require(list(checks) == check.proof_checks(), "Stale dependency audit")
    order = dict.fromkeys([*check.comparator_config()["theorem_names"], *check.ORIGINAL, *checks])
    return {k: (checks[k]["required"], checks[k]["excluded"]) for k in order}


def load(specs):
    cmd = [sys.executable, "scripts/limited.py", "--rss-gib", "10", "--reserve-gib", "3",
           "lake", "env", "lean", "-j1", "-DElab.async=false", "--run"]
    selected = set(specs)
    for required, absent in specs.values():
        selected.update(required + absent)
    # Run a small Lean program so the declaration records stream directly to
    # the pipe. A single #eval would capture the entire output as a message.
    lake = check.ROOT / ".lake"
    lake.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="paths-", dir=lake) as tmp:
        probe = Path(tmp) / "Edges.lean"
        probe.write_text(PROBE, encoding="utf-8")
        result = subprocess.run([*cmd, str(probe), *sorted(selected)], cwd=check.ROOT,
                                stdout=subprocess.PIPE, encoding="utf-8", check=True)
    graph = {}
    for line in result.stdout.splitlines():
        name, module, location, edges, values = json.loads(line)
        check.require(name not in graph, f"Ambiguous declaration {name}")
        path = FILES[module.split(".")[0]] + module.replace(".", "/") + ".lean"
        check.require(set(values) <= set(edges), f"Body edge outside the full closure for {name}")
        graph[name] = (path, location, sorted(set(edges)), sorted(set(values)))
    return graph


def chains(graph, source, body=False):
    reached = {source: [source]}
    pending = deque([source])
    while pending:
        node = pending.popleft()
        for edge in graph[node][3 if body else 2]:
            if edge not in graph or edge in reached:
                continue
            reached[edge] = [*reached[node], edge]
            pending.append(edge)
    return reached


def render(specs, graph, prefix):
    def link(name):
        path, line, _, _ = graph[name]
        anchor = f"#L{line}" if line else ""
        label = name.removeprefix("UniformSkoda.")
        if label.startswith("_private."):
            label = label.split(".0.")[-1].removeprefix("UniformSkoda.")
        return f"[\x60{label}\x60]({prefix}{path}{anchor})"

    header = """# Proof dependencies for referees

Each row traces a dependency checked in [the Lean audit](../scripts/ProofCheck.lean).
The arrows follow references in compiled theorem proofs and definition bodies.
The traversal skips statement types, binder types, forall expressions and unused let values.
Application arguments include implicit arguments. A path shows use in the term and makes no
claim that the conclusion would be unprovable without that result.
Each displayed path is a shortest such path through local and vendored modules.
Click a name to open its source. The UniformSkoda namespace is omitted from the link text.

Required paths are listed under each root. Exclusions are checked by the full audit across all
modules, including external libraries. A root without listed paths still has an axiom check and
a [dependency count](../proof-audit.json). See the [project overview](../README.md) for mathematical scope.
"""
    parts = [header.replace("](../", "](" + prefix)]
    checks = json.loads(check.read(check.REPORT))["proof_checks"]
    goals = check.comparator_config()["theorem_names"]
    count = 0
    for i, (root, (required, absent)) in enumerate(specs.items()):
        if not i:
            parts.append("## Public statements\n")
        if i == len(goals):
            parts.append("## The Original statements\n")
        if i == len(goals) + len(check.ORIGINAL):
            parts.append("## Supporting results\n")
        check.require(root in graph, f"Missing source for {root}")
        seen = chains(graph, root, body=True)
        check.require(len(seen) == checks[root]["body_local_count"],
                      f"Local body closure size differs for {root}")
        complete = chains(graph, root)
        parts.append("### " + link(root) + "\n")
        for target in required:
            check.require(root != target and target in seen, f"No local witness for {root} -> {target}")
            parts.append("- " + " → ".join(link(n) for n in seen[target][1:]))
            count += 1
        for target in absent:
            check.require(target not in complete, f"Excluded dependency {target}")
        if absent:
            parts.append("\nExcluded by the full audit")
            parts.extend("- " + link(target) for target in absent)
        if required or absent:
            parts.append("")
        else:
            parts.append("No specific intermediate lemmas required by the audit.\n")
    print(len(specs), "audited roots,", count, "required local paths,",
          sum(len(a) for _, a in specs.values()), "specified exclusions", file=sys.stderr)
    return "\n".join(parts).strip() + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", type=Path, metavar="FILE", help="Compare with a saved index")
    mode.add_argument("--write", type=Path, metavar="FILE", help="Save an index with relative links")
    args = parser.parse_args()
    path = args.write or args.check
    base = os.path.relpath(check.ROOT, path.parent) if path else "."
    prefix = "" if base == "." else Path(base).as_posix() + "/"
    specs = audit_specs()
    result = render(specs, load(specs), prefix)
    if args.check:
        check.require(path.read_text(encoding="utf-8") == result, f"Stale index {path}")
        print("Reproduced", path)
    elif args.write:
        path.write_text(result, encoding="utf-8")
    else:
        print(result, end="")


if __name__ == "__main__":
    main()
