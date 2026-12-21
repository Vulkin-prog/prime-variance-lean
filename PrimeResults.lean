module

public import PrimeVariance
public import PrimeSpectral.Main
public import PrimeBridge.Zeta
public import AffineGRH.New.Main

/-! # Prime variance with the analytic inputs discharged

The mixed estimates and the lower bounds are also available separately under
explicit analytic hypotheses. This module composes them with the Dirichlet
nonvanishing proof and the estimate for twisted prime sums.
-/

open Filter Finset
open scoped SchwartzMap Classical
noncomputable section
namespace PrimeVariance
@[expose] public section

open Mixed

theorem uniform_prime_twists : UniformTwists :=
  uniform_of_nonvanishing New.grh

variable {f : ℝ → ℂ} {Φ : 𝓢(ℝ, ℂ)} {L ε δ : ℝ}

/-- The two centres in Theorem 1.1 at every individual modulus in the range. -/
theorem theorem_1_1 : IndividualLower :=
  Vaughan.theorem_1_1

/-- Theorem 1.2 for each primitive parity family. -/
theorem theorem_1_2 (hf : BoundedVariationOn f (Set.Icc 0 2)) : ConductorLower f :=
  Vaughan.theorem_1_2 hf

/-- Only the trivial character of conductor one is used in this application. -/
theorem short_prime_count : Height.PrimeCountGM :=
  Height.count_of_zeta (ErdosGRH.zetaNonvanishing_of_GRH New.grh)

theorem short_pnt : Height.ShortPNT :=
  short_prime_count.short

/-- The two short interval assertions in Theorem 1.5. -/
theorem theorem_1_5 (hf : BoundedVariationOn f (Set.Icc 0 1)) : ShortLower f :=
  Height.theorem_1_5_of_short_pnt short_pnt hf

/-- An extension of Theorem 1.5 to moving intervals and a larger band. -/
theorem moving_intervals (hf : BoundedVariationOn f (Set.Icc 0 1)) : ExtendedShort f :=
  uniform_prime_twists.extended hf

/-- Proposition 2.1 with a saving arbitrarily close to the power margin. -/
theorem proposition_2_1 (hf : BoundedVariationOn f (Set.Icc 0 2)) (hΦ : Cutoff Φ 2)
    (hL : 0 < L) (he : 0 < ε) : FullMixed f Φ L ε :=
  uniform_prime_twists.full hf hΦ hL he

theorem short_mixed (hf : BoundedVariationOn f (Set.Icc 0 1)) (hΦ : Cutoff Φ 1)
    (hL : 0 < L) (he : 0 < ε) : ShortMixed f Φ L ε :=
  uniform_prime_twists.short hf hΦ hL he

/-- Stronger than Lemma 10.1 in the range of the paper. -/
theorem lemma_10_1 (hf : BoundedVariationOn f (Set.Icc 0 1)) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ {Z : ℝ}, 1 ≤ Z → Z ≤ X → ∀ {S : ℝ}, 0 ≤ S →
      ∀ {a : ℕ}, 0 < a → S*a ≤ X^2 → ∀ {F : Finset ℕ}, Within F (2*S) →
      ∀ (A : ∀ s, Finset (DC (s*a))), (∀ s ∈ F, ∀ χ ∈ A s, χ ≠ 1) →
      ∑ s ∈ F, ∑ χ ∈ A s, ‖D f X Z χ‖ ≤
        16 * radius f 1 * X^δ * (S^2*a * Real.sqrt X) :=
  uniform_prime_twists.hybrid hf hδ

/-- Both counts of Proposition 8.1 on the longer interval Q ≤ q ≤ X. -/
theorem proposition_8_1 (hf : BoundedVariationOn f (Set.Icc 0 2)) (hΦ : Cutoff Φ 2)
    {θ ν : ℝ} (ht : 0 < θ) (hn : 0 < ν) : Exc.ExceptionalMixed f Φ θ ν :=
  Exc.mixed uniform_prime_twists hf hΦ ht hn

/-- Theorem 1.3, with independent losses for the lower bound and the count. -/
theorem theorem_1_3 (hf : BoundedVariationOn f (Set.Icc 0 2)) : Exc.ExceptionalLower f :=
  Exc.exceptional uniform_prime_twists hf

/-- The positive lower bound of Corollary 1.4, with at most X^ξ exceptional moduli. -/
theorem corollary_1_4 {ξ : ℝ} (hξ : 0 < ξ) : Exc.Near ξ :=
  Exc.near (theorem_1_3 Exc.unitCut_bv) hξ

theorem near_explicit {η : ℝ} (hh : 0 < η) (hu : η ≤ 1/18) :
    ∀ᶠ X : ℝ in atTop, ∃ E : Finset ℕ, (E.card:ℝ) ≤ X^(7*η) ∧
      ∀ {q : ℕ}, ∀ [NeZero q], X^(2/3-η) ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
        η/2*X*Real.log X ≤ V q X :=
  Exc.near_explicit (theorem_1_3 Exc.unitCut_bv) hh hu

/-- Theorem 12.1 for each fixed exponent and both parities. -/
theorem theorem_12_1 {k : ℕ} (hk : 2 ≤ k) (hf : BoundedVariationOn f (Set.Icc 0 2)) :
    Fractional.Lower k f :=
  Fractional.lower hk hf

/-- Corollary 12.2, including the number of large values. -/
theorem corollary_12_2 (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hf' : 0 < energyOn 2 f) : Fractional.FirstMoment f :=
  Fractional.firstMoment (theorem_12_1 (by decide) hf) hf hf'


/-- Prescribed coefficient c on the entire tail starting at X^(2/3-η).
The proof uses the verified half-plane nonvanishing estimate. -/
theorem prescribed_rate {η c : ℝ} (hh : 0 ≤ η) (hc : 0 < c) (hs : η+c < 1/6) :
    Tradeoff.Bound η c (3*η+2*c) :=
  Tradeoff.strong (theorem_1_3 Exc.unitCut_bv) hh hc hs

end
end PrimeVariance
