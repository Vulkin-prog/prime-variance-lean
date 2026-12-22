#!/usr/bin/env python3
"""Compile the proof notes without changing the comparison interface."""
import os
import re
import subprocess
import tempfile
from pathlib import Path

MODULES = {
    "MomentMethod": "PrimeVariance.Law",
    "ExponentialLaw": "PrimeVariance.Gaussian",
    "ParityCount": "PrimeVariance.Fractional",
    "TranslatedCost": "PrimeVariance.Cost",
    "BandOverlap": "PrimeVariance.BandOverlap",
    "DivisorDrift": "PrimeVariance.BandOverlap",
    "LowerSampling": "PrimeVariance.BandOverlap",
    "LowerSlice": "PrimeVariance.BandOverlap",
    "Polarization": "PrimeVariance.BandOverlap",
    "SharpMoment": "PrimeVariance.BandOverlap",
    "CountingWeight": "PrimeVariance.Unweighted",
    "CountingPairing": "PrimeVariance.Unweighted",
    "CountingPowers": "PrimeVariance.Unweighted",
    "CountingMass": "PrimeVariance.Unweighted",
    "PrimeNumbers": "PrimeVariance.Unweighted",
    "CountWindows": "PrimeVariance.Unweighted",
    "CountExceptions": "PrimeVariance.Unweighted",
    "CountFractional": "PrimeVariance.Unweighted",
    "CountBlock": "PrimeVariance.Unweighted",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(build):
    folder = Path("ProofNotes")
    (build / folder).mkdir()
    env = os.environ.copy()
    roots = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(build), *roots])
    lean = ["lean", "-DautoImplicit=false"]
    names = []
    for module, namespace in MODULES.items():
        src = folder / (module + ".lean")
        dst = build / folder / (module + ".olean")
        subprocess.run(lean + ["-o", dst, src], check=True, env=env)
        declarations = re.findall(r"^theorem\s+(\S+)", src.read_text(), re.M)
        names.extend(namespace + "." + n for n in declarations)
    if len(names) != 206 or len(set(names)) != len(names):
        raise SystemExit("Check the list of theorems in the proof notes.")
    script = build / "Audit.lean"
    script.write_text(
        "".join(f"import ProofNotes.{m}\n" for m in MODULES)
        + "".join(f"#print axioms {n}\n" for n in names)
    )
    output = subprocess.check_output(lean + [script.name], cwd=build, env=env, text=True)
    print(output, end="")
    verified = set()
    for line in output.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
        if not match:
            continue
        name, axioms = match.groups()
        if axioms and not set(axioms.split(", ")) <= ALLOWED:
            raise SystemExit(f"Unexpected axiom for {name}.")
        verified.add(name)
    if verified != set(names):
        raise SystemExit("Missing or unexpected declarations in the audit.")
    print(f"{len(verified)} declarations audited")


if __name__ == "__main__":
    os.chdir(Path(__file__).resolve().parents[1])
    with tempfile.TemporaryDirectory() as tmp:
        audit(Path(tmp))
