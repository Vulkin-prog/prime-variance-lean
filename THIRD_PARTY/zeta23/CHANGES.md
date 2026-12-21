# Explicit formula for a primitive character

We use Zeta23.ThmE.EF_lit_chi_L with a fixed compactly supported test translated by log X. See [the application](../../PrimeSpectral/Main.lean) and [the transfer of the leading constant](../../PrimeSpectral/Transfer.lean). Neither the Gaussian criteria nor the theorem about the proportion of zeros on the critical line is needed here.

## Sources

* [Anthropic, PBC, Zeta23](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/zeta23) provides the compact-support formula.
* [James Campbell Ross Stuart Kerr, port to the Lean module system](https://github.com/QuantQJ/palomar-lfunction-gaussian/tree/73b9ecfb367dcd9c69871c92d18b116e121663e8/Zeta23), PALOMAR-2026-12-06-000030 v1, provides the immediate source. The [NOTICE](NOTICE), [licence](LICENSE) and [porting record](PORTING.md) here apply to that source. Their references to the full 105 files and the surrounding project describe the upstream distribution.

## Changes in prime-variance-lean

The repository includes 85 modules of that port. The target is Lean and Mathlib 4.37.1. The seven modified files carry individual notices. For the other 78 files the source bytes match the port. No retained theorem has been weakened or given a new hypothesis.

* In [ThmE/FullLineChi.lean](../../Zeta23/ThmE/FullLineChi.lean) remove the unused import of the comparison of trace matrices.
* In [ThmE/EFLitChi.lean](../../Zeta23/ThmE/EFLitChi.lean) retain the two definitions of the literature formula, the identity for the gamma factor, its growth estimate and the integrability lemma. Import the definitions in ThmE.Hypotheses directly. The omitted declarations convert the formula into estimates for a different test and its matrix entries. These two import changes remove the need for the aggregate Mathlib import.
* In [ExplicitFormula.lean](../../Zeta23/ExplicitFormula.lean) open the Pointwise scope for negation of a set.
* In [Analytic/RectangleLogDeriv.lean](../../Zeta23/Analytic/RectangleLogDeriv.lean) rewrite a set difference as an intersection with a complement before applying the neighbourhood lemma.
* In [FromPNTPlus/ZetaBounds.lean](../../Zeta23/FromPNTPlus/ZetaBounds.lean) make the two open sets in the intersection explicit.
* In [LinAlg/Inertia.lean](../../Zeta23/LinAlg/Inertia.lean) and [LinAlg/Sylvester.lean](../../Zeta23/LinAlg/Sylvester.lean) use Matrix.finrank_range_mulVecLin to identify the dimension of the image with the matrix rank.

OpenAI Codex (GPT-6) prepared these changes for the project in December 2026.
