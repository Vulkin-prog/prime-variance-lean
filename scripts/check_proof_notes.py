#!/usr/bin/env python3
"""Compile the proof notes without changing the comparison interface."""
import argparse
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
    "LocalPowers": "PrimeVariance.Unweighted",
    "LocalCounts": "PrimeVariance.Unweighted",
    "LocalSignal": "PrimeVariance.Unweighted",
    "LocalPair": "PrimeVariance.Unweighted",
    "LocalLower": "PrimeVariance.Unweighted",
    "LocalVariance": "PrimeVariance.Unweighted",
    "CountTwists": "PrimeVariance.Unweighted",
    "PairFormula": "PrimeVariance.Pairs",
    "PairSize": "PrimeVariance.Pairs",
    "PairFamilies": "PrimeVariance.Pairs",
    "PairEndpoint": "PrimeVariance.Pairs",
    "PairPeriod": "PrimeVariance.Pairs",
    "PairLocal": "PrimeVariance.Pairs",
    "PairGram": "PrimeVariance.Pairs",
    "PairSieve": "PrimeVariance.Pairs",
    "PairLog": "PrimeVariance.Pairs",
    "PairEuler": "PrimeVariance.Pairs",
    "PairShifts": "PrimeVariance.Pairs",
    "PairWeights": "PrimeVariance.Pairs",
    "PairAsymptotic": "PrimeVariance.Pairs",
    "JointBounds": "PrimeVariance.Exceptions",
    "JointTail": "PrimeVariance.Exceptions",
    "JointGrid": "PrimeVariance.Exceptions",
    "JointWeights": "PrimeVariance.Exceptions",
    "JointAverage": "PrimeVariance.Exceptions",
    "JointMain": "PrimeVariance.Exceptions",
    "WindowSieve": "PrimeVariance.Endpoints",
    "WindowWeights": "PrimeVariance.Endpoints",
    "WindowShifts": "PrimeVariance.Endpoints",
    "WindowReflection": "PrimeVariance.Endpoints",
    "WindowGram": "PrimeVariance.Endpoints",
    "WindowParity": "PrimeVariance.Endpoints",
    "WindowLog": "PrimeVariance.Endpoints",
    "WindowMainTerm": "PrimeVariance.Endpoints",
    "WindowPNT": "PrimeVariance.Endpoints",
    "PrimitiveFraction": "PrimeVariance.Endpoints",
    "ConductorCost": "PrimeVariance.Endpoints",
    "FactorBudget": "PrimeVariance.Endpoints",
    "SparseConductors": "PrimeVariance.Endpoints",
    "WindowVariants": "PrimeVariance.Endpoints",
    "WindowResults": "PrimeVariance.Endpoints",
    "WindowZeta": "PrimeVariance.Endpoints",
    "SieveWidth": "PrimeVariance.Exceptions.Direct",
    "SieveProfile": "PrimeVariance.Exceptions.Direct",
    "SieveAverage": "PrimeVariance.Exceptions.Direct",
    "ExactParity": "PrimeVariance.Fractional",
    "DivisorConstant": "PrimeVariance.Fractional",
    "TotientConstant": "PrimeVariance.Fractional",
    "PrimitiveProduct": "PrimeVariance.Fractional",
    "InducedSigns": "PrimeVariance.AtOne",
    "InducedNorm": "PrimeVariance.AtOne",
    "InducedHeight": "PrimeVariance.AtOne",
    "InducedWeights": "PrimeVariance.AtOne",
    "SignGram": "PrimeVariance.AtOne",
    "SignEstimate": "PrimeVariance.AtOne",
    "SignAgreement": "PrimeVariance.AtOne",
    "FourthThirdSign": "PrimeVariance.AtOne",
    "StableThird": "PrimeVariance.AtOne",
    "LimitSample": "PrimeVariance.AtOne",
    "FirstConstants": "PrimeVariance.AtOne",
    "IndividualFirst": "PrimeVariance.AtOne",
    "CutoffProduct": "PrimeVariance.ConductorSieve",
    "ConductorBasis": "PrimeVariance.ConductorSieve",
    "ConductorProbe": "PrimeVariance.ConductorSieve",
    "ConductorLevel": "PrimeVariance.ConductorSieve",
    "ConductorEnergy": "PrimeVariance.ConductorSieve",
    "ConductorGap": "PrimeVariance.ConductorSieve",
    "ConductorLimit": "PrimeVariance.ConductorSieve",
    "ConductorInitial": "PrimeVariance.ConductorSieve",
    "ConductorFirst": "PrimeVariance.ConductorSieve",
    "ConductorWeight": "PrimeVariance.ConductorSieve",
    "ConductorScale": "PrimeVariance.ConductorSieve",
    "ConductorMany": "PrimeVariance.ConductorSieve",
    "ConductorWeights": "PrimeVariance.ConductorSieve",
    "LateDiagonal": "PrimeVariance.ConductorSieve",
    "LateTerms": "PrimeVariance.ConductorSieve",
    "LateRemainder": "PrimeVariance.ConductorSieve",
    "LateEnergy": "PrimeVariance.ConductorSieve",
    "LateLists": "PrimeVariance.ConductorSieve",
    "LateMixtures": "PrimeVariance.ConductorSieve",
    "LateResults": "PrimeVariance.ConductorSieve",
    "LateDirections": "PrimeVariance.ConductorSieve",
    "LateZero": "PrimeVariance.ConductorSieve",
    "MassLayers": "PrimeVariance.ConductorSieve",
    "MassInclusion": "PrimeVariance.ConductorSieve",
    "MassLimit": "PrimeVariance.ConductorSieve",
    "RowAverage": "PrimeVariance.ConductorSieve",
    "RowSquare": "PrimeVariance.ConductorSieve",
    "ExactSmall": "PrimeVariance.ConductorSieve",
    "ExactSurvival": "PrimeVariance.ConductorSieve",
    "ExactSigns": "PrimeVariance.ConductorSieve",
    "ExactMain": "PrimeVariance.ConductorSieve",
    "ExactError": "PrimeVariance.ConductorSieve",
    "ExactMoment": "PrimeVariance.ConductorSieve",
    "ExactRange": "PrimeVariance.ConductorSieve",
    "SliceExponent": "PrimeVariance.DensityProof",
    "SliceRange": "PrimeVariance.DensityProof",
    "SliceData": "PrimeVariance.DensityProof",
    "SliceFactors": "PrimeVariance.DensityProof",
    "SliceWeights": "PrimeVariance.DensityProof",
    "SliceSparse": "PrimeVariance.DensityProof",
    "SliceSplit": "PrimeVariance.DensityProof",
    "SliceResponse": "PrimeVariance.DensityProof",
    "SliceColumns": "PrimeVariance.DensityProof",
    "SliceBands": "PrimeVariance.DensityProof",
    "SliceRows": "PrimeVariance.DensityProof",
    "SliceTail": "PrimeVariance.DensityProof",
    "SliceTheorem": "PrimeVariance.DensityProof",
    "SharpLog": "PrimeVariance.DensityProof",
    "SharpEdges": "PrimeVariance.DensityProof",
    "SharpNorms": "PrimeVariance.DensityProof",
    "SharpIntegral": "PrimeVariance.DensityProof",
    "SharpDecay": "PrimeVariance.DensityProof",
    "SharpGamma": "PrimeVariance.DensityProof",
    "SharpArch": "PrimeVariance.DensityProof",
    "SharpFormula": "PrimeVariance.DensityProof",
    "SliceZeros": "PrimeVariance.DensityProof",
    "SliceLocal": "PrimeVariance.DensityProof",
    "SliceHeight": "PrimeVariance.DensityProof",
    "SliceHeightEdge": "PrimeVariance.DensityProof",
    "SliceLevels": "PrimeVariance.DensityProof",
    "SliceMajorant": "PrimeVariance.DensityProof",
    "SliceCost": "PrimeVariance.DensityProof",
    "SliceInput": "PrimeVariance.DensityProof",
    "SliceLine": "PrimeVariance.DensityProof",
    "SliceMain": "PrimeVariance.DensityProof",
    "IntervalGroups": "PrimeVariance.IntervalPair",
    "IntervalRegroup": "PrimeVariance.IntervalPair",
    "IntervalCosts": "PrimeVariance.IntervalPair",
    "IntervalBox": "PrimeVariance.IntervalPair",
    "IntervalScale": "PrimeVariance.IntervalPair",
    "IntervalOctave": "PrimeVariance.IntervalPair",
    "IntervalPrefix": "PrimeVariance.IntervalPair",
    "IntervalSupport": "PrimeVariance.IntervalPair",
    "IntervalMass": "PrimeVariance.IntervalPair",
    "IntervalProducts": "PrimeVariance.IntervalPair",
    "IntervalFourth": "PrimeVariance.IntervalPair",
    "IntervalPairing": "PrimeVariance.IntervalPair",
    "IntervalRoom": "PrimeVariance.IntervalPair",
    "IntervalBand": "PrimeVariance.IntervalPair",
    "IntervalLarge": "PrimeVariance.IntervalPair",
    "IntervalTotal": "PrimeVariance.IntervalPair",
    "IntervalStage": "PrimeVariance.IntervalPair",
    "IntervalAverage": "PrimeVariance.IntervalPair",
    "IntervalEntry": "PrimeVariance.IntervalPair",
    "IntervalSlack": "PrimeVariance.IntervalPair",
    "IntervalMixed": "PrimeVariance.IntervalPair",
    "IntervalPrimitive": "PrimeVariance.IntervalPair",
    "IntervalLift": "PrimeVariance.IntervalPair",
    "IntervalLower": "PrimeVariance.IntervalPair",
    "IntervalForms": "PrimeVariance.IntervalPair",
    "IntervalMain": "PrimeVariance.IntervalPair",
    "LocalMain": "PrimeVariance.Unweighted",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def audit(build, without_composition):
    modules = dict(MODULES)
    if {p.stem for p in Path("ProofNotes").glob("*.lean")} != set(modules):
        raise SystemExit("Check the list of modules in the proof notes.")
    if without_composition:
        del modules["IntervalMain"]
        del modules["SliceMain"]
        del modules["LocalMain"]
        del modules["JointMain"]
        del modules["WindowZeta"]
        print("Skipping the final composition with PrimeResults.")
    expected = 1134 if without_composition else 1156
    folder = Path("ProofNotes")
    (build / folder).mkdir()
    env = os.environ.copy()
    roots = [str(Path(p).resolve()) for p in env["LEAN_PATH"].split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(build), *roots])
    lean = ["lean", "-DautoImplicit=false"]
    names = []
    for module, namespace in modules.items():
        src = folder / (module + ".lean")
        dst = build / folder / (module + ".olean")
        subprocess.run(lean + ["-o", dst, src], check=True, env=env)
        declarations = re.findall(r"^theorem\s+(\S+)", src.read_text(), re.M)
        names.extend(namespace + "." + n for n in declarations)
    if len(names) != expected or len(set(names)) != len(names):
        raise SystemExit("Check the list of theorems in the proof notes.")
    script = build / "Audit.lean"
    script.write_text(
        "".join(f"import ProofNotes.{m}\n" for m in modules)
        + "".join(f"#print axioms {n}\n" for n in names)
    )
    output = subprocess.check_output(lean + [script.name], cwd=build, env=env, text=True)
    print(output, end="")
    verified = set()
    for line in output.splitlines():
        match = re.fullmatch(r"'(\S+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--without-composition", action="store_true",
                        help="omit only the twenty-two theorems importing PrimeResults")
    args = parser.parse_args()
    os.chdir(Path(__file__).resolve().parents[1])
    with tempfile.TemporaryDirectory() as tmp:
        audit(Path(tmp), args.without_composition)
