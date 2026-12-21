#!/usr/bin/env python3
"""Read the compiled proof graph for the exact Comparator selection."""
import json
from collections import deque
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
FULL = {"smallerSet", "movingIntervals", "improvedRate"}
ZETA = {"shortIntervals"}
NONVANISHING = "New.grh"
ZETA_BRIDGE = "PrimeVariance.short_prime_count"
EXPLICIT_FORMULA = "Zeta23.ThmE.EF_lit_chi_L"
TWIST_BRIDGE = "PrimeVariance.uniform_prime_twists"


def collect(targets):
    output = subprocess.check_output(
        ["lake", "env", "lean", "--run", "scripts/DependencyAudit.lean", *targets],
        cwd=ROOT, text=True)
    data = {}
    for line in output.splitlines():
        name, module, kind, *children = json.loads(line)
        if name in data or kind == "axiom":
            raise ValueError(f"Unexpected declaration {name}")
        data[name] = (module, kind, children)
    return data


def visit(root, data):
    queue = deque([root])
    parent = {root: None}
    while queue:
        here = queue.popleft()
        for child in data[here][2]:
            if child not in parent:
                parent[child] = here
                queue.append(child)
    return parent


def path(name, parent):
    out = []
    while name in parent:
        out.append(name)
        name = parent[name]
    return out[::-1]


def audit(name, data):
    key = name.rsplit(".", 1)[1]
    if data[name][:2] != ("VarianceSolution", "theorem"):
        raise ValueError(f"Unexpected root {name}")
    seen = visit(name, data)
    edges = {n for n in seen if data[n][0].split(".")[0] in ("AffineGRH", "ErdosGRH", "Zeta23")}
    route = "Dirichlet" if key in FULL else "zeta" if key in ZETA else "direct"
    expected = {NONVANISHING: route != "direct", TWIST_BRIDGE: route == "Dirichlet",
                ZETA_BRIDGE: route == "zeta", EXPLICIT_FORMULA: key == "spectral"}
    for n, present in expected.items():
        if (n in seen) != present:
            raise ValueError(f"Check the path from {name} to {n}")
    boundary = set()
    for node in seen.keys() - edges:
        boundary.update(child for child in data[node][2] if child in edges)
    return {"input": route, "references": sorted(data[name][2]),
            "project_theorems": sum(data[n][1] == "theorem" for n in seen if n not in edges),
            "analytic_boundary": sorted(boundary), "path_to_grh": path(NONVANISHING, seen),
            "path_to_explicit_formula": path(EXPLICIT_FORMULA, seen)}


def main():
    names = json.loads((ROOT / "comparator.json").read_text())["theorem_names"]
    data = collect(names)
    report = {name: audit(name, data) for name in names}
    if sys.argv[1:] == ["--json"]:
        print(json.dumps(report, indent=2, ensure_ascii=False))
    elif not sys.argv[1:]:
        for name, info in report.items():
            print(f"{info['input']:10} {name}")
    else:
        raise SystemExit("usage: python3 scripts/routes.py [--json]")


if __name__ == "__main__":
    main()
