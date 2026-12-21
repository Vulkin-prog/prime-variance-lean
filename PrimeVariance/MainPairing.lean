module

public import PrimeVariance.FamilyScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The main term in the mixed moment after parity normalization -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open MeasureTheory
open scoped SchwartzMap

variable {X J L x Z H P₀ P : ℝ} {q : ℕ} {σ : Sign} {f : ℝ → ℂ} {Φ : 𝓢(ℝ, ℂ)}

/-- Both the original and the translated interval are covered. -/
def MainPairing (f : ℝ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (J L : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {x Z H P₀ P : ℝ}, Grid x Z J (2*X) →
    Gap q X Z H P₀ P → X^L ≤ H → q % 4 ≠ 2 → ∀ σ : Sign,
    ‖average q σ (fun χ => primeSum f x Z J χ * conj (testSum (band P₀ P) sharp Φ x Z χ)) -
      (bandMass (band P₀ P) : ℂ) * (Z * pairingIntegral f Φ J)‖ ≤ 2*Z

/-- The error is uniform over all subsets, so real weights between zero
and one can be inserted without estimating their derivatives. -/
theorem UniformTwists.main_on (h : UniformTwists) (hJ : 1 ≤ J)
    (hf : BoundedVariationOn f (Set.Icc 0 J)) (hΦ : Cutoff Φ J) (hL : 0 < L) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {x Z H P₀ P : ℝ}, Grid x Z J (2*X) →
      Gap q X Z H P₀ P → X^L ≤ H → q % 4 ≠ 2 → ∀ σ : Sign, ∀ I ⊆ band P₀ P,
      ‖average q σ (fun χ => primeSum f x Z J χ * conj (testSum I sharp Φ x Z χ)) -
        (bandMass I : ℂ) * (Z * pairingIntegral f Φ J)‖ ≤ 2*Z := by
  let δ := L/2/15
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [h.pairing hf hΦ (half_pos hL),h δ hd, bounds_twice hd, large_range hd,
    power_gap hL,(tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (radius (product f Φ) J)),
    eventually_ge_atTop (1:ℝ)] with X he hp hk hm hs hr hx q x Z H P₀ P g ha hgap h4 σ I hI
  have hq := ha.below.trans ha.height
  have h₁ := hm ha.q_large hq h4 σ
  have hu := hs.2.trans hgap
  have hs₀ := ha.sharp hk
  have hsI : Support I sharp P₀ P (X^δ) :=
    ⟨fun l hl => hs₀.sqfree l (hI hl), fun l hl => hs₀.lower l (hI hl),
      fun l hl => hs₀.upper l (hI hl), fun l hl => hs₀.coeff l (hI hl)⟩
  have hmI : bandMass I ≤ X^δ :=
    le_trans (sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => by positivity)) (ha.mass_le hk)
  have ht := he g ha hsI σ
  let T := diagonal f x Z J I sharp Φ
  rw [← sub_add_sub_cancel _ T _,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact h₁.normalize hk.pos.le ha.Zpos.le ha.Hpos (by positivity) hu _ _ ht
  · have hb := hp.nonneg
    have ht' : 10*(X^δ)^3 ≤ H :=
      (mul_le_mul_of_nonneg_right hs.1 (by positivity : 0 ≤ (X^δ)^3)).trans
        ((mul_comm _ _).le.trans hu)
    apply (g.signal hJ hk (zero_le_one.trans ha.Pge) ha.upper hb
      (fun _ hj => hp.trivial hk.scale hj) hf hr hsI.within hsI.sqfree).trans
    exact ha.signal_cost hk.one ht' hx hmI (radius_nonneg _ _) hr

theorem UniformTwists.main (h : UniformTwists) (hJ : 1 ≤ J)
    (hf : BoundedVariationOn f (Set.Icc 0 J)) (hΦ : Cutoff Φ J) (hL : 0 < L) :
    MainPairing f Φ J L := by
  filter_upwards [h.main_on hJ hf hΦ hL] with X he q x Z H P₀ P g ha hgap h4 σ
  exact he g ha hgap h4 σ _ (Subset.refl _)

/-- All analytic estimates except for the cost of the smooth test have
already been used in this implication. -/
theorem main_project (hJ : 0 ≤ J) (hf : BoundedVariationOn f (Set.Icc 0 J)) (hΦ : Cutoff Φ J)
    (hm : ‖average q σ (fun χ => primeSum f x Z J χ *
      conj (testSum (band P₀ P) sharp Φ x Z χ)) -
      (bandMass (band P₀ P) : ℂ) * (Z * pairingIntegral f Φ J)‖ ≤ 2*Z)
    (hc : mean q σ (fun χ => ‖testSum (band P₀ P) sharp Φ x Z χ‖^2) ≤
      Z * bandMass (band P₀ P) * Smooth.energy Φ + Z) :
    Z * bandMass (band P₀ P) * (energyOn J f - energyOn J (f - ⇑Φ)) - 5 * Z ≤
      mean q σ (fun χ => ‖primeSum f x Z J χ‖^2) := by
  have he := project (A := primeSum f x Z J)
    (B := testSum (band P₀ P) sharp Φ x Z) hJ hf hΦ hm hc
  rwa [show 5 * Z = 2 * (2 * Z) + Z by ring]

end Mixed

end
end PrimeVariance
