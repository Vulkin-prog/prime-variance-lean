# Coverage of the original paper

Numbering follows the [published v1](https://doi.org/10.5281/zenodo.25442185). A reduction that assumes an estimate is counted separately from a proof of the estimate. The four support propositions and four lemmas are tracked alongside the five theorems and two corollaries.

| Result | Claim | Status |
| --- | --- | --- |
| Theorem 1.1 | Lower bound at one modulus | Both centres proved directly |
| Theorem 1.2 | Primitive characters of either parity | Lower bound proved directly |
| Theorem 1.3 | Exceptional moduli | Both conclusions proved directly, with an improved count |
| Corollary 1.4 | Positive bound below the two-thirds threshold | Proved directly, with a stronger count also via New.grh |
| Theorem 1.5 | Short interval variance | Both conclusions proved via a local prime count, discharged using the zeta case of New.grh. The extension uses all characters |
| Proposition 2.1 | Mixed moment | Proved directly and with a stronger exponent via New.grh |
| Proposition 2.2 | Test function cost | Proved with power saving and arbitrary squarefree subsets |
| Lemma 4.1 | Large sieve | Proved for the operator and its adjoint |
| Lemma 5.1 | Paired moment | Proved for Schwartz weights and all positive lengths |
| Lemma 6.1 | Character sums over reduced fractions | Proved, with an explicit finite strengthening |
| Proposition 8.1 | Exceptional set estimate | Both counts proved directly, with a smaller bound |
| Lemma 10.1 | Hybrid short moment | Proved directly, with a stronger inequality also via New.grh |
| Theorem 12.1 | Fractional moments | Proved directly for every fixed k ≥ 2 |
| Corollary 12.2 | First moments | Both conclusions proved via Theorem 12.1 |
| Proposition 12.3 | Gaussian moments | Proved uniformly in the full range for both primitive parities |

## Analytic inputs

[PrimeResults.lean](../PrimeResults.lean) supplies the nonvanishing theorem to the bridge. Its declarations theorem_1_1, theorem_1_2, theorem_1_3, corollary_1_4, near_explicit, theorem_1_5, moving_intervals, proposition_2_1, proposition_8_1, short_mixed, lemma_10_1, theorem_12_1 and corollary_12_2 use only the standard Lean axioms. The lower-level files retain the explicit statements of every estimate used in this alternative proof. The original paper proves these results without invoking Dirichlet GRH.

## Conventions

All declarations below are in the namespace PrimeVariance. The positive integer modulus is the first argument of V. The sum runs over the units of ZMod q. The sharp cutoff includes all positive integers at most the floor of a real X. The interval convention is $(X,X+Z]$.

* [Variance.lean](../PrimeVariance/Variance.lean) proves sum_classMass, variance_eq, varianceAt_eq, shift_to_X and V_le_shift. The last two give the exact relation and the one-way implication used in Theorem 1.1.
* [Character.lean](../PrimeVariance/Character.lean) gives gram_energy for any finite family. Applying it to all characters and subtracting twist_one gives parseval and (1.4) in V_eq.
* [Primitive.lean](../PrimeVariance/Primitive.lean) proves sum_lifts, moebius_select, gram_primitive, and the two parity cases of (3.1) in gram_family.
* [Count.lean](../PrimeVariance/Count.lean) gives phiStar_eq_card, primitive_empty for the excluded moduli, and twice_card_family for (3.2).
* [Divisors.lean](../PrimeVariance/Divisors.lean) proves divisor_subpower and eventually_family_lower for both signs.

## Lemma 6.1

* [Spacing.lean](../PrimeVariance/Spacing.lean) proves the real determinant and packing bounds, culminating in Spacing.rectangle.
* [Fractions.lean](../PrimeVariance/Fractions.lean) proves the congruence and signed counting steps in FractionBox.fiber_bound and FractionBox.offdiag_hits.
* [GramBound.lean](../PrimeVariance/GramBound.lean) gives gram_error_le for any family of characters.
* [FractionMoment.lean](../PrimeVariance/FractionMoment.lean) proves FractionBox.second_moment, FractionBox.second_moment_mean and lemma_6_1. The proof uses no analytic hypotheses.

## Lemma 4.1

* [Phase.lean](../PrimeVariance/Phase.lean) and [SieveNorm.lean](../PrimeVariance/SieveNorm.lean) prove finite orthogonality, transposition, and the adjoint inequality.
* [Grid.lean](../PrimeVariance/Grid.lean) and [Farey.lean](../PrimeVariance/Farey.lean) prove the additive large sieve and the spacing of reduced residues.
* [Gauss.lean](../PrimeVariance/Gauss.lean) uses Mathlib's primitive Gauss sum identities to prove multiplicative_to_additive.
* [LargeSieve.lean](../PrimeVariance/LargeSieve.lean) proves lemma_4_1 in both directions with the same explicit constant for arbitrary restricted families.

## Lemma 5.1

* [Convolution.lean](../PrimeVariance/Convolution.lean) and [AbelWeights.lean](../PrimeVariance/AbelWeights.lean) control products, divisor losses, and finite sums with row-dependent weights.
* [Schwartz.lean](../PrimeVariance/Schwartz.lean) and [Poisson.lean](../PrimeVariance/Poisson.lean) prove the scaled Poisson identity and its version for primitive characters, Smooth.poisson_character.
* [Samples.lean](../PrimeVariance/Samples.lean) and [SmoothMoment.lean](../PrimeVariance/SmoothMoment.lean) give partial summation, the limit of the boundary term, and Paired.variable_moment.
* [Paired.lean](../PrimeVariance/Paired.lean) proves lemma_5_1. It keeps the squared coefficient norm and quantifies the subpower loss.

## Proposition 2.2

* [Ramanujan.lean](../PrimeVariance/Ramanujan.lean) connects the divisor formula to the additive characters in the definition of the test.
* [RamanujanTransform.lean](../PrimeVariance/RamanujanTransform.lean) proves Smooth.poisson_ramTwist. [ParityTransform.lean](../PrimeVariance/ParityTransform.lean) pairs the two frequency signs.
* [Band.lean](../PrimeVariance/Band.lean) proves the exact partition of the squarefree support and the identity local_mass.
* [Test.lean](../PrimeVariance/Test.lean) gives test_slices_le and test_dual_norm, the reduction of the cost to the second moment of the transformed test.
* [Energy.lean](../PrimeVariance/Energy.lean), [Sampling.lean](../PrimeVariance/Sampling.lean) and [Density.lean](../PrimeVariance/Density.lean) give Plancherel, uniform sampling for every step and the coprimality density.
* [Rectangle.lean](../PrimeVariance/Rectangle.lean) embeds the finite polynomial into FractionBox. [Subpower.lean](../PrimeVariance/Subpower.lean) bounds the divisor and mass factors at once.
* [Diagonal.lean](../PrimeVariance/Diagonal.lean) estimates the entire diagonal in one range. [Tail.lean](../PrimeVariance/Tail.lean) gives arbitrary power decay beyond the rectangle.
* [Mean.lean](../PrimeVariance/Mean.lean), [SliceMoment.lean](../PrimeVariance/SliceMoment.lean) and [Recombine.lean](../PrimeVariance/Recombine.lean) assemble the finite estimate Cost.finite.
* [Cost.lean](../PrimeVariance/Cost.lean) proves Cost.subset, cost_power and proposition_2_2, with uniformity expressed by one threshold for all moduli and endpoints.

## Proposition 2.1

* [DivisorSums.lean](../PrimeVariance/DivisorSums.lean) proves multiplicativity of the Ramanujan sum, its exact value at an integer and the average moebius_ramanujan.
* [Conductors.lean](../PrimeVariance/Conductors.lean) gives sum_conductors, the bijection with lifted primitive characters, and expand_congruence.
* [Translate.lean](../PrimeVariance/Translate.lean) proves Translate.expand_full, the combined expansion of the two divisibility conditions in §3 on units.
* [Mangoldt.lean](../PrimeVariance/Mangoldt.lean) and [WeightBound.lean](../PrimeVariance/WeightBound.lean) give the bound for prime powers on excluded residue classes, and the pointwise test bound of §2.
* [Shift.lean](../PrimeVariance/Shift.lean) and [OffDiagonal.lean](../PrimeVariance/OffDiagonal.lean) extract the diagonal and keep track of the exact parity correction.
* [Model.lean](../PrimeVariance/Model.lean) and [Restoration.lean](../PrimeVariance/Restoration.lean) extend the character formula, estimate the resulting error and prove Mixed.reduction. The remaining input is a bound for the expanded sums over nonzero shifts.
* [Reindex.lean](../PrimeVariance/Reindex.lean) and [ShiftWeight.lean](../PrimeVariance/ShiftWeight.lean) reorder the primitive terms by conductor and keep their shift weights.
* [Small.lean](../PrimeVariance/Small.lean) proves Mixed.Block.principal and Mixed.Block.small for arbitrary origins of the shift interval. [SingleSieve.lean](../PrimeVariance/SingleSieve.lean) gives first and second moment bounds with arbitrary bounded coefficients in one interval.
* [Layers.lean](../PrimeVariance/Layers.lean), [ConductorBound.lean](../PrimeVariance/ConductorBound.lean) and [FiniteMixed.lean](../PrimeVariance/FiniteMixed.lean) prove Mixed.finite_mixed from a uniform twisted prime sum bound. Mixed.PrimeEstimate is an explicit hypothesis at this step.
* [Variation.lean](../PrimeVariance/Variation.lean), [ScaledGrid.lean](../PrimeVariance/ScaledGrid.lean) and [ShiftInterval.lean](../PrimeVariance/ShiftInterval.lean) discharge the weight and support hypotheses for a bounded variation function paired against a Schwartz cutoff. Mixed.Grid.scheme applies both at zero and in a translated interval.

## The prime estimate and Lemma 10.1

* [SharpTwists.lean](../PrimeVariance/SharpTwists.lean) gives partial summation for the centred prime sums. [PrimeInput.lean](../PrimeVariance/PrimeInput.lean) handles all conductors up to $(2X)^2$ and all integer prefixes through $2X$ simultaneously.
* [PrimeBridge.lean](../PrimeBridge.lean) proves Mixed.uniform_of_nonvanishing. It imports the analytic bridge from [ErdosGRH](../ErdosGRH/NOTICE) and takes Dirichlet nonvanishing to the right of $1/2$ as a hypothesis.
* [Hybrid.lean](../PrimeVariance/Hybrid.lean) proves Mixed.UniformTwists.hybrid. It applies to arbitrary subsets of nonprincipal characters at the indicated moduli. It uses only the first term in the estimate of Lemma 10.1.
* [BandGap.lean](../PrimeVariance/BandGap.lean) and [PowerLoss.lean](../PrimeVariance/PowerLoss.lean) give the simultaneous power saving at all interval origins. [Pairing.lean](../PrimeVariance/Pairing.lean) restores complex conjugation and identifies the original test. [MixedMoment.lean](../PrimeVariance/MixedMoment.lean) proves Mixed.UniformTwists.full and Mixed.UniformTwists.short. The former gives the normalized statement of Proposition 2.1 for every $\varepsilon>0$ with error at most $X^{1-\lambda+\varepsilon}$.

## The logarithmic mass and the diagonal

* [BandIdentity.lean](../PrimeVariance/BandIdentity.lean), [BandFormula.lean](../PrimeVariance/BandFormula.lean) and [BandError.lean](../PrimeVariance/BandError.lean) prove band_asymptotic with one absolute error bound for every $1\le P_0\le P$.
* [Signal.lean](../PrimeVariance/Signal.lean) proves Mixed.arithmetic_signal, reducing the diagonal to an ordinary weighted prime sum with error at most $2PK^2$ for a test weight bounded by $K$.
* [Riemann.lean](../PrimeVariance/Riemann.lean) and [PrimeMass.lean](../PrimeVariance/PrimeMass.lean) treat real endpoints and arbitrary bounded variation weights. Mixed.Grid.signal accepts a separate bound for the untwisted prime sums.
* [Approx.lean](../PrimeVariance/Approx.lean) proves approximation by smooth functions with compact support strictly inside the interval. [Projection.lean](../PrimeVariance/Projection.lean) proves the exact residual-square identity.
* [FamilyScale.lean](../PrimeVariance/FamilyScale.lean) and [MainPairing.lean](../PrimeVariance/MainPairing.lean) account for the actual number of primitive characters of each parity. Mixed.UniformTwists.main derives the main term of §7 from the prime estimate. Mixed.main_project is the implication from this main term and the test cost to a lower bound with explicit losses.
* [Width.lean](../PrimeVariance/Width.lean) fixes the power loss and accounts for the uniform error. [CoreLower.lean](../PrimeVariance/CoreLower.lean) applies Proposition 2.2 at the initial origin. [Conductor.lean](../PrimeVariance/Conductor.lean) proves Mixed.UniformTwists.conductor, the exact lower bound in Theorem 1.2 from the explicit estimate on individual prime twists.
* [Imprimitive.lean](../PrimeVariance/Imprimitive.lean) and [Transfer.lean](../PrimeVariance/Transfer.lean) yield the finite loss estimate Mixed.transfer for induced characters. [ChangeWidth.lean](../PrimeVariance/ChangeWidth.lean) and [LargeConductors.lean](../PrimeVariance/LargeConductors.lean) give uniform control in the whole range of admissible moduli.
* [Individual.lean](../PrimeVariance/Individual.lean) proves Mixed.individual_of_pairing and Mixed.UniformTwists.individual, including all moduli congruent to two modulo four in Theorem 1.1.

## Theorem 1.5

* [Translation.lean](../PrimeVariance/Translation.lean) and [ShiftSupport.lean](../PrimeVariance/ShiftSupport.lean) locate the three possible frequency windows by autocorrelation. [Peaks.lean](../PrimeVariance/Peaks.lean) and [ShiftError.lean](../PrimeVariance/ShiftError.lean) count nonzero products in the windows and give a coprime sampling bound for each step.
* [ShiftDiagonal.lean](../PrimeVariance/ShiftDiagonal.lean) and [ShiftCost.lean](../PrimeVariance/ShiftCost.lean) prove Cost.translated_subset with power saving. [ShortCore.lean](../PrimeVariance/ShortCore.lean) proves Mixed.moving_of_pairing, including the passage to induced characters.
* [ShortVariance.lean](../PrimeVariance/ShortVariance.lean) gives Parseval for complex weights. [ShortWidth.lean](../PrimeVariance/ShortWidth.lean) computes the width and compares it with the original. [Short.lean](../PrimeVariance/Short.lean) gives both Mixed.UniformTwists.extended and Mixed.UniformTwists.interval. The implication from the extension to the published result is Mixed.ExtendedShort.original.

## Proposition 8.1

* [Periods.lean](../PrimeVariance/Periods.lean) and [Adjoint.lean](../PrimeVariance/Adjoint.lean) prove the character estimates. [Regular.lean](../PrimeVariance/Regular.lean), [Columns.lean](../PrimeVariance/Columns.lean), [Sweep.lean](../PrimeVariance/Sweep.lean) and [Sections.lean](../PrimeVariance/Sections.lean) separate the weights.
* [LocalWeights.lean](../PrimeVariance/LocalWeights.lean) proves the factorisation Mixed.Exc.term_packet. [Remainder.lean](../PrimeVariance/Remainder.lean) proves Mixed.Exc.Data.squared and Mixed.Exc.Data.remove_principal with the prefix estimate explicit.
* [ExceptionalCount.lean](../PrimeVariance/ExceptionalCount.lean), [ExceptionalError.lean](../PrimeVariance/ExceptionalError.lean) and [ExceptionalTail.lean](../PrimeVariance/ExceptionalTail.lean) remove the exceptional moduli for the two signs at once. The result Mixed.Exc.finite_tail is uniform on the full tail.
* [ExceptionalRange.lean](../PrimeVariance/ExceptionalRange.lean) checks both the uniqueness of the solution of (1.8) and the exponent comparison. [ExceptionalMixed.lean](../PrimeVariance/ExceptionalMixed.lean) proves the estimate under UniformTwists. The closed result is **PrimeVariance.proposition_8_1** in [PrimeResults.lean](../PrimeResults.lean).

## Theorem 1.3 and Corollary 1.4

* [ExceptionalSignal.lean](../PrimeVariance/ExceptionalSignal.lean) and [ExceptionalLower.lean](../PrimeVariance/ExceptionalLower.lean) give the sharp band lower bound for each primitive parity.
* [ExceptionalMultiples.lean](../PrimeVariance/ExceptionalMultiples.lean) proves Mixed.Exc.weighted for both the primitive families and the full sum over nonprincipal characters. [Exceptional.lean](../PrimeVariance/Exceptional.lean) gives both parts of Theorem 1.3 with a single exceptional set. Only the primitive part excludes the congruence class two modulo four.
* [NearThreshold.lean](../PrimeVariance/NearThreshold.lean) proves the stronger form of Corollary 1.4 with explicit exponents. The public conclusions in [PrimeResults.lean](../PrimeResults.lean) are theorem_1_3, corollary_1_4 and near_explicit.

## Proposition 12.3

* [LogSpace.lean](../PrimeVariance/LogSpace.lean) and [Mellin.lean](../PrimeVariance/Mellin.lean) prove uniform decay and the two-variable inversion formula for the smooth weights.
* [Pole.lean](../PrimeVariance/Pole.lean) and [PoleLimit.lean](../PrimeVariance/PoleLimit.lean) evaluate one pair by real Laplace integrals. [PoleProduct.lean](../PrimeVariance/PoleProduct.lean) evaluates the sum over all bijections. The theorem Gaussian.poles_limit concerns the paired poles. The full multiplicative diagonal follows from the subsequent comparison.
* [Matching.lean](../PrimeVariance/Matching.lean) gives the finite matching inequality. [ZetaBound.lean](../PrimeVariance/ZetaBound.lean), [Frequency.lean](../PrimeVariance/Frequency.lean) and [ZetaShape.lean](../PrimeVariance/ZetaShape.lean) prove the polynomially weighted majorant Gaussian.global_bound for the quotient and the sum of poles.
* [Surfaces.lean](../PrimeVariance/Surfaces.lean) and [PoleComparison.lean](../PrimeVariance/PoleComparison.lean) prove the pointwise cancellation and compare with the sum of poles away from coincidences. [Coordinates.lean](../PrimeVariance/Coordinates.lean) treats the Jacobian and null sets. [SpectralBounds.lean](../PrimeVariance/SpectralBounds.lean), [Dominant.lean](../PrimeVariance/Dominant.lean) and [ChartError.lean](../PrimeVariance/ChartError.lean) supply the integrable majorant. [Comparison.lean](../PrimeVariance/Comparison.lean) gives Gaussian.compare under the explicit hypotheses ModelRange and Follows. The required arithmetic estimates are proved below.
* [RootAverage.lean](../PrimeVariance/RootAverage.lean) treats the finite phase average. [Expansion.lean](../PrimeVariance/Expansion.lean), [RootExpansion.lean](../PrimeVariance/RootExpansion.lean), [EulerWeight.lean](../PrimeVariance/EulerWeight.lean), [EulerInverse.lean](../PrimeVariance/EulerInverse.lean) and [EulerLocal.lean](../PrimeVariance/EulerLocal.lean) prove the summable majorant Gaussian.good_bound for primes outside the modulus.
* [PairBound.lean](../PrimeVariance/PairBound.lean), [EulerControl.lean](../PrimeVariance/EulerControl.lean) and [EulerChart.lean](../PrimeVariance/EulerChart.lean) control variation across a pairing. [EulerBad.lean](../PrimeVariance/EulerBad.lean) proves the sharper bound at a divisor of the modulus. [EulerGood.lean](../PrimeVariance/EulerGood.lean) proves the identity on the surface and the fixed-prime limit in both cases.
* [PrimeDivisors.lean](../PrimeVariance/PrimeDivisors.lean), [BadSum.lean](../PrimeVariance/BadSum.lean) and [FiniteCorrection.lean](../PrimeVariance/FiniteCorrection.lean) prove the bound and the limit for the normalized product over any finite set of primes. The comparison with the global zeta factors also requires a tail estimate.
* [EulerZeta.lean](../PrimeVariance/EulerZeta.lean) and [EulerTail.lean](../PrimeVariance/EulerTail.lean) identify the quotient using Mathlib's zeta product and control the tail uniformly in the integration variables. A sufficient finite cutoff exists for every positive width. [EulerModel.lean](../PrimeVariance/EulerModel.lean) integrates the finite average exactly. [EulerLimit.lean](../PrimeVariance/EulerLimit.lean) gives Gaussian.model_limit without any unproved arithmetic estimate. This completes the multiplicative model on the transform side. The following files carry out the transfer to characters.
* [Radical.lean](../PrimeVariance/Radical.lean) and [PhaseModel.lean](../PrimeVariance/PhaseModel.lean) establish prime support and finite orthogonality for the ratios. [DoubleDivisors.lean](../PrimeVariance/DoubleDivisors.lean), [PhaseWeights.lean](../PrimeVariance/PhaseWeights.lean), [PhaseInversion.lean](../PrimeVariance/PhaseInversion.lean) and [PhaseBand.lean](../PrimeVariance/PhaseBand.lean) identify the model with the polynomial on the original smooth band, with a finite frequency cutoff. [PhaseCharacter.lean](../PrimeVariance/PhaseCharacter.lean) proves the exact transformation on the character side with its Gauss factor.
* [RatioTable.lean](../PrimeVariance/RatioTable.lean) and [RatioPower.lean](../PrimeVariance/RatioPower.lean) collect repeated products by equality in the rational numbers. [ShortRatio.lean](../PrimeVariance/ShortRatio.lean) proves Gaussian.short_moment. The error for the truncated character moment is bounded by the truncated model moment times $(PJ)^k q^{-1+\varepsilon}$ whenever the conclusion of Lemma 6.1 holds.
* [PhaseTail.lean](../PrimeVariance/PhaseTail.lean), [PacketBound.lean](../PrimeVariance/PacketBound.lean) and [PhaseTransfer.lean](../PrimeVariance/PhaseTransfer.lean) give the full moment comparison before passage to the limit. [MomentRange.lean](../PrimeVariance/MomentRange.lean) checks the exponents and the admissible region. [MomentLimit.lean](../PrimeVariance/MomentLimit.lean) proves Gaussian.proposition_12_3. Neither the prime-twist estimate nor the half-plane nonvanishing proof is used here.
* [FractionalHolder.lean](../PrimeVariance/FractionalHolder.lean) and [Plateau.lean](../PrimeVariance/Plateau.lean) give the dual estimate and the real smoothing. [FractionalWeights.lean](../PrimeVariance/FractionalWeights.lean) uses the subset estimate to compute the lower bound. [FractionalScale.lean](../PrimeVariance/FractionalScale.lean) and [Fractional.lean](../PrimeVariance/Fractional.lean) give Theorem 12.1 with the stated constant and uniformity.
* [ConductorDensity.lean](../PrimeVariance/ConductorDensity.lean) bounds the number of characters of either sign in a dyadic block above and below by explicit multiples of the square of the endpoint.
* [BlockSieve.lean](../PrimeVariance/BlockSieve.lean) gives the upper second moment by Chebyshev and the large sieve. [FirstInterpolation.lean](../PrimeVariance/FirstInterpolation.lean) proves the interpolation and the count of large values. [FourthThird.lean](../PrimeVariance/FourthThird.lean) and [FirstMoment.lean](../PrimeVariance/FirstMoment.lean) prove Corollary 12.2 using the case k = 2 of Theorem 12.1.

## Second proof of the main lower bound

The primary proof of Theorems 1.1 and 1.2 now follows §§3–5. It is independent of the verified half-plane nonvanishing theorem. The same method applies in §12.

* [RectangleCut.lean](../PrimeVariance/RectangleCut.lean) and [Bisection.lean](../PrimeVariance/Bisection.lean) give exact variable-prefix and dyadic decompositions.
* [Bilinear.lean](../PrimeVariance/Bilinear.lean), [VaughanIdentity.lean](../PrimeVariance/VaughanIdentity.lean), [ConvolutionCut.lean](../PrimeVariance/ConvolutionCut.lean), [LinearCut.lean](../PrimeVariance/LinearCut.lean) and [Vaughan.lean](../PrimeVariance/Vaughan.lean) reduce the weighted family estimate to two finite hypotheses on character prefixes and rectangles.
* [RectangleCosts.lean](../PrimeVariance/RectangleCosts.lean), [VaughanScales.lean](../PrimeVariance/VaughanScales.lean), [LongScales.lean](../PrimeVariance/LongScales.lean), [RectanglePrices.lean](../PrimeVariance/RectanglePrices.lean) and [PairedTests.lean](../PrimeVariance/PairedTests.lean) supply the two scale calculations. The required family and weight estimates are specified by Vaughan.Tests.
* [PrimitivePrefix.lean](../PrimeVariance/PrimitivePrefix.lean) and [SmoothPrefix.lean](../PrimeVariance/SmoothPrefix.lean) supply the two Pólya–Vinogradov estimates. [UniformShifts.lean](../PrimeVariance/UniformShifts.lean), [Allowance.lean](../PrimeVariance/Allowance.lean) and [ConductorFamily.lean](../PrimeVariance/ConductorFamily.lean) verify all the hypotheses in Vaughan.Tests.
* [ProfileEdges.lean](../PrimeVariance/ProfileEdges.lean), [DividedShifts.lean](../PrimeVariance/DividedShifts.lean) and [FibreSum.lean](../PrimeVariance/FibreSum.lean) handle partial summation and gcd classes. [LocalBand.lean](../PrimeVariance/LocalBand.lean) and [ConductorTotal.lean](../PrimeVariance/ConductorTotal.lean) sum all conductor ranges.
* [DirectStage.lean](../PrimeVariance/DirectStage.lean) and [DirectMixed.lean](../PrimeVariance/DirectMixed.lean) prove Vaughan.proposition_2_1 directly for every $\kappa<\lambda/16$. The standalone statement is Vaughan.DirectMixed. The larger saving in PrimeResults.proposition_2_1 uses the separate proof of Dirichlet nonvanishing.
* [OrdinaryPNT.lean](../PrimeVariance/OrdinaryPNT.lean) keeps the common sum over primes in the diagonal contribution, then evaluates that sum with Mathlib’s Chebyshev.tendsto_psi_div_atTop. [DirectLower.lean](../PrimeVariance/DirectLower.lean) proves Vaughan.theorem_1_2 and Vaughan.theorem_1_1, including both centres at every modulus.

* For §12, Fractional.plateau_pairing in [FractionalWeights.lean](../PrimeVariance/FractionalWeights.lean) uses Vaughan.raw_on followed by Vaughan.raw_limit. Thus Fractional.lower and Fractional.firstMoment are independent of any hypothesis on zeros in the critical strip.

## A direct proof of Proposition 8.1

* [PrimeMoment.lean](../PrimeVariance/PrimeMoment.lean) proves the fourth-thirds moment with the depth-three Heath-Brown identity. [SplitPrimes.lean](../PrimeVariance/SplitPrimes.lean) and [MovingSum.lean](../PrimeVariance/MovingSum.lean) apply it at varying cutoffs.
* [BandRange.lean](../PrimeVariance/BandRange.lean) switches at the square root scale. [AbsoluteRows.lean](../PrimeVariance/AbsoluteRows.lean) and [LargeUnion.lean](../PrimeVariance/LargeUnion.lean) bound the complete rows and the exceptional set.
* [OptimalSize.lean](../PrimeVariance/OptimalSize.lean) gives both counts for the same set. [DirectExceptional.lean](../PrimeVariance/DirectExceptional.lean) proves Sift.proposition_8_1. The savings are explicit in the mixed estimate and no zero estimate enters this proof.
* [DirectPrimitive.lean](../PrimeVariance/DirectPrimitive.lean) and [DirectVariance.lean](../PrimeVariance/DirectVariance.lean) prove Sift.theorem_1_3 and Sift.corollary_1_4 with the direct count. The proof uses the ordinary prime number theorem without a rate.

## A direct proof of Lemma 10.1

* [HybridSieve.lean](../PrimeVariance/HybridSieve.lean) and [SmoothHybrid.lean](../PrimeVariance/SmoothHybrid.lean) give the discrete moments. [WindowBox.lean](../PrimeVariance/WindowBox.lean) treats complete products. The argument for smooth factors uses Poisson summation with both signs of the frequency.
* [WindowHeathBrown.lean](../PrimeVariance/WindowHeathBrown.lean) uses five copies of the truncated Möbius factor. [IntervalModes.lean](../PrimeVariance/IntervalModes.lean) gives an explicit approximation on the logarithmic grid. [WindowPrefix.lean](../PrimeVariance/WindowPrefix.lean) bounds the total error and every prefix.
* [WindowWeights.lean](../PrimeVariance/WindowWeights.lean) restores bounded variation. [WindowStatement.lean](../PrimeVariance/WindowStatement.lean) treats the more general family with $a\mid e$ and $D=S^2e$. [DirectHybrid.lean](../PrimeVariance/DirectHybrid.lean) proves Height.lemma_10_1 for every subfamily of the primitive nonprincipal characters. The factor $\sqrt{Z/X}$ is the paper's $T^{-1/2}$.

## The displaced interval in Section 11

* [GridVariation.lean](../PrimeVariance/GridVariation.lean) and [ShortEdges.lean](../PrimeVariance/ShortEdges.lean) bound the cumulative variation for arbitrary displacements. [ShortFibre.lean](../PrimeVariance/ShortFibre.lean) exchanges prefixes with the character sum and [ShortPair.lean](../PrimeVariance/ShortPair.lean) applies the hybrid bound. [BandSavings.lean](../PrimeVariance/BandSavings.lean) keeps track of both cutoffs.
* [StripTotal.lean](../PrimeVariance/StripTotal.lean) adds the principal term and all conductor bands. [StripStage.lean](../PrimeVariance/StripStage.lean) restores divisibility restrictions, diagonal and parity. The estimate applies to general supported coefficients.
* [ResidueMean.lean](../PrimeVariance/ResidueMean.lean) improves the treatment of small conductors by counting residue classes before applying the supremum bound. [StripMixed.lean](../PrimeVariance/StripMixed.lean) proves Height.short_mixed with every $\kappa<\lambda/3$.
* [StripDiagonal.lean](../PrimeVariance/StripDiagonal.lean) introduces Height.ShortPNT, a statement about unweighted increments of the Mangoldt sum. [StripPrimitive.lean](../PrimeVariance/StripPrimitive.lean) and [StripLower.lean](../PrimeVariance/StripLower.lean) give both conclusions of Theorem 1.5 assuming just that input.
* [PrimeBridge/Zeta.lean](../PrimeBridge/Zeta.lean) uses the explicit formula for conductor one. [PrimeResults.lean](../PrimeResults.lean) supplies the required nonvanishing theorem by restriction to the zeta case. This proof of the prime count differs from the reference to Guth and Maynard in v1.
* The final route also proves the exact input from [Guth and Maynard, Corollary 1.3](https://arxiv.org/abs/2405.20552v2) as PrimeVariance.short_prime_count. The deduction of Theorem 1.5 from that statement alone is [Height.theorem_1_5_of_prime_count](../PrimeVariance/Subdivision.lean). It does not import the nonvanishing library.

### Corollary 1.4 with a prescribed coefficient

[Tradeoff.lean](../PrimeVariance/Tradeoff.lean) separates the three parameters of the corollary. Tradeoff.direct uses Sift.theorem_1_3. Tradeoff.strong takes an explicit exceptional estimate as input. The declaration prescribed_rate in [PrimeResults.lean](../PrimeResults.lean) discharges it with the other proof of Theorem 1.3. See [the calculation](changes.md#prescribing-the-coefficient-in-corollary-14).

## Equation (7.3) and the explicit formula

* [Transform.lean](../PrimeSpectral/Transform.lean) gives the change of variables from Mathlib's Mellin transform to the real-line Fourier transform used in Zeta23. [Prime.lean](../PrimeSpectral/Prime.lean) identifies both legs of the prime term, including the vanishing leg, and checks the dilation used in Theorem 1.2.
* [Archimedean.lean](../PrimeSpectral/Archimedean.lean) removes the conductor contribution by Fourier inversion. A fixed bound depending only on the test and parity suffices for the gamma factor.
* [Transfer.lean](../PrimeSpectral/Transfer.lean) propagates the error with a small relative loss and a bounded absolute loss. [Main.lean](../PrimeSpectral/Main.lean) applies Zeta23.ThmE.EF_lit_chi_L and proves the lower bound with the actual multiplicity of each zero. The [porting record](../THIRD_PARTY/zeta23/CHANGES.md) gives the source revisions.
