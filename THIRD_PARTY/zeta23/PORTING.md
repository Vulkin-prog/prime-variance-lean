# Port to Lean 4.35.0, Mathlib v4.35.0 and Lean's module system

## Sources

| | Source | Lean / Mathlib there |
|---|---|---|
| The sixteen proof files outside `Zeta23/` | folder `lg/` of https://github.com/QuantQJ/lfunction-gaussian-lean at commit `5e93eb51e34763aa7dab259e854e5e9616f078b2` | Lean `v4.33.0-rc2`, Mathlib `51e6992efd06126df61a496bebf8f49482a4e129` |
| The 105 files under `Zeta23/` | folder `zeta23` of https://github.com/anthropics/formal-math at commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b` (Apache-2.0, Copyright 2026 Anthropic, PBC; see `NOTICE`) | the same |

Here: Lean `v4.35.0`, Mathlib `v4.35.0` (revision `56a005855ea17e0b0958f73ec801ae140b0a1679`).
In the source repository the sixteen files are compiled as an extra library inside a checkout of
formal-math. Here the part of `zeta23` they need is included, so that the project depends on
Mathlib only.

## What was copied from zeta23

The import closure of the sixteen files inside `zeta23`: starting from their `import Zeta23.…`
lines and following `import Zeta23.…` lines. At the pinned commit this is 106 modules. One of
them, `Zeta23.FromPNTPlus.Tactic.AdditiveCombination`, is not included (see "Non-mechanical
changes", item 2), which leaves the 105 modules below, 36083 lines in the source. Module names and
paths are unchanged (`zeta23/Zeta23/X.lean` is `Zeta23/X.lean`). No other file of formal-math is
included: not `Zeta23.lean`, not its `Challenge`/`Solution` layer, not its headline theorems.
`lake build` compiles every file under `Zeta23/` (`globs = ["Zeta23.+"]` in `lakefile.toml`).

## Mechanical changes (script `verification/port.py`)

In each of the 105 + 16 files:

1. a line `module` and a blank line are inserted before the first `import` (the header comments
   stay first);
2. every `import X` becomes `public import X`;
3. a blank line and the line `@[expose] public section` are inserted after the last import;
4. in the files under `Zeta23/` only, a six-line comment is inserted before `module`, after the
   original header: it names the upstream repository, commit and licence and says that the file
   was modified.

`Zeta23/FromPNTPlus/EulerMaclaurin.lean` is already a module upstream; it gets only step 4.
No declaration, statement, proof, attribute, option, docstring or original header comment is
touched by these steps, and no `private` modifier is added or removed.

## Non-mechanical changes (script `verification/repairs.py`)

26 places in 14 files, all under `Zeta23/`. The sixteen files of the author needed none. No
statement of a definition, lemma or theorem is changed; every change is an import line or a step
inside a proof. `verification/repairs.diff` is the complete diff between the mechanical port of
the source and the files here, produced by `verification/port_check.py`.

1. **Added imports (5 files).** The declaration used exists in Mathlib v4.35.0 but is no longer
   imported through the file's other imports.
   - `Zeta23/FromPNTPlus/EulerMaclaurin.lean`: `public import Mathlib.MeasureTheory.Function.Floor`
     (for `fun_prop` on `⌊x⌋₊` in `aestronglyMeasurable_B1`). PrimeNumberTheoremAnd made the same
     change between its tags v4.32.2 and v4.35.0.
   - `Zeta23/FromPNTPlus/Mertens.lean`: `public import Mathlib.Algebra.Order.Floor.Semifield`
     (`Nat.floor_div_natCast`).
   - `Zeta23/FromPNTPlus/StrongPNTPrefix.lean`:
     `public import Mathlib.Analysis.Complex.RemovableSingularity`
     (`Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable`, used in
     `cauchy_formula_deriv`).
   - `Zeta23/FromPNTPlus/ZetaBounds.lean`: `public import Mathlib.Analysis.PSeriesComplex`
     (`Complex.summable_one_div_nat_cpow`, used in `ZetaSum_aux3` and `Zeta0EqZeta`).
   - `Zeta23/GammaFacts/StirlingVert.lean`:
     `public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv` (`Complex.hasDerivAt_log`,
     used in `hasDerivAt_log_add`).
2. **The tactic `additive_combination` (1 file, 2 places).** Upstream's
   `Zeta23/FromPNTPlus/Tactic/AdditiveCombination.lean` imports
   `Mathlib.Tactic.LinearCombinationPrime`, which Mathlib v4.35.0 does not have. Its only use is one
   line of `RectanglePullToNhdOfPole'` in `Zeta23/FromPNTPlus/ResidueCalcOnRectangles.lean`:
   `additive_combination h₁ + … + h₈` is replaced by `linear_combination (norm := abel) h₁ + … + h₈`,
   the import line is removed, and the tactic file is not included. PrimeNumberTheoremAnd made the
   same change between its tags v4.32.2 and v4.35.0.
3. **`logDeriv_mul`, `logDeriv_prod` (6 files, 8 places).** In Mathlib v4.35.0 these lemmas are
   stated for the pointwise product `f * g` and `∏ i ∈ s, f i`; the forms for
   `fun x => f x * g x` and `fun x => ∏ i ∈ s, f i x`, which the rewrites here need, are
   `logDeriv_fun_mul` and `logDeriv_fun_prod`. The name is replaced inside `rw [...]`:
   - `Zeta23/Analytic/RectangleLogDeriv.lean` (2 places, in the proof of
     `rectangleIntegral'_mul_logDeriv_of_poles`),
   - `Zeta23/RvM/GammaSide.lean` (1), `Zeta23/ThmE/GammaSideChi.lean` (1),
     `Zeta23/ThmE/CountByIntegralChi.lean` (2), `Zeta23/WeilEF/GammaRBracket.lean` (1),
   - `Zeta23/WeilEF/Landau.lean` (`logDeriv_prod` to `logDeriv_fun_prod`, in `logDeriv_zero_prod`).
4. **`Finset.prod_le_prod`, `Finset.prod_le_one` (2 files, 4 places).** In Mathlib v4.35.0 the
   versions for products of nonnegative reals are `Finset.prod_le_prod₀` and `Finset.prod_le_one₀`.
   Renamed in `Zeta23/FromPNTPlus/StrongPNTPrefix.lean` (2 places) and `Zeta23/WeilEF/Landau.lean`
   (2 places). PrimeNumberTheoremAnd has `Finset.prod_le_prod₀` at the same two places of its
   `StrongPNT.lean` at tag v4.35.0.
5. **A side goal of `positivity` (2 files, 6 places).** In
   `(Real.continuousAt_log (by positivity)).comp (continuousAt_id.div_const _)` the side goal is now
   elaborated as `id τ / (2 * π) ≠ 0`, which `positivity` does not prove. Replaced by
   `(by simp only [id_eq]; positivity)` in `Zeta23/GammaFacts/IntMu.lean` (4 places) and
   `Zeta23/ThmE/IntMuChi.lean` (2 places).
6. **One identity of real fractions (1 file, 1 place).** In `BorelCaratheodoryDeriv` of
   `Zeta23/FromPNTPlus/StrongPNTPrefix.lean` the auxiliary equation `hr'` was proved by
   `field_simp; ring`, which no longer closes it. It is now proved by
   `rw [div_eq_div_iff …]; ring` with the two denominators shown nonzero by `linarith`, the proof
   PrimeNumberTheoremAnd has at tag v4.35.0.

Check: `verification/port_check.py` redoes the mechanical port from the two source checkouts and
compares; 107 files are identical to it and 14 differ, by the lines of `repairs.diff`
(`verification/port_check.txt`). Running `port.py` and then `repairs.py` on the sources reproduces
the 121 ported files.

## Things a reader should know

- Lean 4.35.0 reports deprecation warnings in many of the ported files (for instance
  `Set.mem_setOf_eq`, `if_pos`, `push_neg`). The deprecated names still work and were left as they
  are.
- Docstrings and comments are those of the sources. Some refer to files that are not in this
  repository, to the Lean and Mathlib versions of the source, or to the paper the upstream library
  formalizes.
- `@[expose] public section` makes every non-`private` declaration of a file public and exposes
  every definition body. This was chosen because it changes no declaration.
- `lakefile.toml` sets the two Lean options of upstream's `zeta23/lakefile.toml`
  (`pp.unicode.fun`, `relaxedAutoImplicit = false`), under which the sixteen files were also
  compiled in the source repository.
- `AxiomCheck.lean` (one of the sixteen files) prints the axioms of 25 theorems of the proof
  modules during the build.

## New files (in neither source)

`Challenge.lean`, `Solution.lean`, `Statements.lean`, `Verify.lean`, `comparator.json`,
`formalization.yaml`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `README.md`,
`PORTING.md`, `NOTICE`, `.github/workflows/palomar-preflight.yml`, `verification/`.
`LICENSE` is the Apache-2.0 text, identical in both sources.

## The files

Sixteen files from `lg/` (4819 lines in the source):

| File | Lines in source |
|---|---|
| `AbstractGaussianCriterion.lean` | 972 |
| `AxiomCheck.lean` | 35 |
| `ExpSumLowerBound.lean` | 153 |
| `ExplicitFormula.lean` | 201 |
| `GaussianTest.lean` | 646 |
| `HorizontalDecay.lean` | 126 |
| `LGauss.lean` | 16 |
| `LGauss/Abstract.lean` | 333 |
| `LGauss/Dirichlet.lean` | 359 |
| `LGauss/Limit.lean` | 379 |
| `LGauss/Product.lean` | 190 |
| `LGauss/Sqrt5.lean` | 226 |
| `PrimePowerBound.lean` | 378 |
| `RealSideBound.lean` | 126 |
| `Reduction.lean` | 216 |
| `TestFunctions.lean` | 463 |

105 modules from `zeta23` (36083 lines in the source):

| Module | Lines in source |
|---|---|
| `Zeta23.Analytic.RectangleLogDeriv` | 386 |
| `Zeta23.Analytic.Stirling` | 280 |
| `Zeta23.Assembly` | 1633 |
| `Zeta23.Assembly.Inputs` | 69 |
| `Zeta23.Chebyshev` | 1211 |
| `Zeta23.Defs` | 339 |
| `Zeta23.Defs.Counting` | 66 |
| `Zeta23.Defs.LeafIntegrals` | 206 |
| `Zeta23.ExplicitFormula` | 734 |
| `Zeta23.ExplicitFormula.Bridge` | 204 |
| `Zeta23.FromPNTPlus.Auxiliary` | 88 |
| `Zeta23.FromPNTPlus.EulerMaclaurin` | 92 |
| `Zeta23.FromPNTPlus.Fourier` | 199 |
| `Zeta23.FromPNTPlus.Mathlib.Analysis.SpecialFunctions.Log.Basic` | 28 |
| `Zeta23.FromPNTPlus.Mertens` | 202 |
| `Zeta23.FromPNTPlus.Rectangle` | 280 |
| `Zeta23.FromPNTPlus.ResidueCalcOnRectangles` | 1153 |
| `Zeta23.FromPNTPlus.Sobolev` | 371 |
| `Zeta23.FromPNTPlus.StrongPNTPrefix` | 482 |
| `Zeta23.FromPNTPlus.ZetaBounds` | 3060 |
| `Zeta23.FromPNTPlus.ZetaConj` | 41 |
| `Zeta23.GammaFacts` | 121 |
| `Zeta23.GammaFacts.Complete` | 32 |
| `Zeta23.GammaFacts.IntMu` | 524 |
| `Zeta23.GammaFacts.Mu` | 464 |
| `Zeta23.GammaFacts.Series` | 499 |
| `Zeta23.GammaFacts.StirlingVert` | 642 |
| `Zeta23.Hypotheses` | 159 |
| `Zeta23.Hypotheses.GzGp` | 148 |
| `Zeta23.LinAlg` | 12 |
| `Zeta23.LinAlg.HermitianPosPart` | 204 |
| `Zeta23.LinAlg.Inertia` | 138 |
| `Zeta23.LinAlg.PosIndex` | 127 |
| `Zeta23.LinAlg.RankTrace` | 267 |
| `Zeta23.LinAlg.Sylvester` | 309 |
| `Zeta23.LinAlg.VonNeumann` | 204 |
| `Zeta23.LinAlg.Weyl` | 136 |
| `Zeta23.PiFacts` | 427 |
| `Zeta23.Poisson.PaperFT` | 162 |
| `Zeta23.Prelude.InstancePriorities` | 30 |
| `Zeta23.PrimeSideA.Basic` | 1385 |
| `Zeta23.PrimeSideA.Defs` | 157 |
| `Zeta23.PrimeSideA.Ends` | 176 |
| `Zeta23.PrimeSideA.EndsCore` | 698 |
| `Zeta23.PrimeSideA.EndsE1` | 901 |
| `Zeta23.PrimeSideA.EndsE2` | 452 |
| `Zeta23.PrimeSideA.EndsNu` | 821 |
| `Zeta23.PrimeSideA.EndsWeighted` | 244 |
| `Zeta23.PrimeSideTemp` | 102 |
| `Zeta23.RvM.BacklundDefs` | 33 |
| `Zeta23.RvM.CountByIntegral` | 165 |
| `Zeta23.RvM.Defs` | 52 |
| `Zeta23.RvM.Fold` | 203 |
| `Zeta23.RvM.GammaSide` | 202 |
| `Zeta23.RvM.Halving` | 87 |
| `Zeta23.RvM.LocalCount` | 298 |
| `Zeta23.RvM.ReZeroCount` | 364 |
| `Zeta23.RvM.ZetaGrowth` | 236 |
| `Zeta23.Statement` | 190 |
| `Zeta23.Statement.Seam` | 113 |
| `Zeta23.Statement.SeamClosed` | 50 |
| `Zeta23.Tail` | 691 |
| `Zeta23.Tail.Basic` | 75 |
| `Zeta23.Tail.Count` | 499 |
| `Zeta23.Tail.Grid` | 143 |
| `Zeta23.Tail.RankOne` | 178 |
| `Zeta23.ThmE.AssemblyQ` | 559 |
| `Zeta23.ThmE.ContourChi` | 137 |
| `Zeta23.ThmE.CountByIntegralChi` | 240 |
| `Zeta23.ThmE.EFLitChi` | 397 |
| `Zeta23.ThmE.FoldChi` | 239 |
| `Zeta23.ThmE.FullLineChi` | 299 |
| `Zeta23.ThmE.FullLineChiAssembly` | 204 |
| `Zeta23.ThmE.FullLineChiFold` | 171 |
| `Zeta23.ThmE.FullLineChiProof` | 651 |
| `Zeta23.ThmE.GammaFactsChiProof` | 420 |
| `Zeta23.ThmE.GammaSideChi` | 183 |
| `Zeta23.ThmE.GzGpChi` | 70 |
| `Zeta23.ThmE.HorizontalChi` | 160 |
| `Zeta23.ThmE.Hypotheses` | 241 |
| `Zeta23.ThmE.IntMuChi` | 666 |
| `Zeta23.ThmE.LGrowth` | 347 |
| `Zeta23.ThmE.LandauChi` | 139 |
| `Zeta23.ThmE.LocalCountChi` | 256 |
| `Zeta23.ThmE.MainChi` | 265 |
| `Zeta23.ThmE.PrimeSideChi` | 1439 |
| `Zeta23.ThmE.SeamL` | 372 |
| `Zeta23.ThmE.Statement` | 150 |
| `Zeta23.ThmE.TracesHypChi` | 62 |
| `Zeta23.ThmE.VerticalLineChi` | 228 |
| `Zeta23.TracesBoundsE` | 59 |
| `Zeta23.WeilEF.Contour` | 197 |
| `Zeta23.WeilEF.FullLine` | 426 |
| `Zeta23.WeilEF.FullLineAssembly` | 92 |
| `Zeta23.WeilEF.GammaRBracket` | 131 |
| `Zeta23.WeilEF.GoodHeights` | 354 |
| `Zeta23.WeilEF.Horizontal` | 172 |
| `Zeta23.WeilEF.Landau` | 661 |
| `Zeta23.WeilEF.Main` | 273 |
| `Zeta23.WeilEF.VerticalLine` | 788 |
| `Zeta23.WeilEF.XiLogDeriv` | 118 |
| `Zeta23.WeilEF.ZeroSumLimit` | 89 |
| `Zeta23.WeilEF.ZeroSummability` | 249 |
| `Zeta23.WeilEF.ZeroSummabilityGen` | 6 |
| `Zeta23.ZetaReflect` | 329 |
