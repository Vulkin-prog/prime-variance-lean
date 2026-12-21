module

public import PrimeVariance.Width
public import PrimeVariance.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lower bounds at the original conductor -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open MeasureTheory
open scoped SchwartzMap

variable {X J L x Z U P₀ P δ ε : ℝ} {q : ℕ} {σ : Sign} {f : ℝ → ℂ} {Φ : 𝓢(ℝ, ℂ)}

/-- The exact cost input in the common argument. -/
def CostAt (q : ℕ) (σ : Sign) (x Z P₀ P : ℝ) (Φ : 𝓢(ℝ, ℂ)) :=
  mean q σ (fun χ => ‖testSum (band P₀ P) sharp Φ x Z χ‖^2) ≤
    Z * bandMass (band P₀ P) * Smooth.energy Φ + Z

/-- A single test and a single slack work for all admissible scales. -/
theorem conditional_lower (hJ : 1 ≤ J) (hf : BoundedVariationOn f (Set.Icc 0 J))
    (hδ : 0 < δ) (he : 0 < ε)
    (h : ∀ (Φ : 𝓢(ℝ, ℂ)), Cutoff Φ J → ∀ L : ℝ, 0 < L → MainPairing f Φ J L) :
    ∃ (L : ℝ) (Φ : 𝓢(ℝ, ℂ)), 0 < L ∧ Cutoff Φ J ∧
      ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z U x : ℝ}, Grid x Z J (2*X) → Admissible q X Z U δ →
      q % 4 ≠ 2 → ∀ σ : Sign,
      CostAt q σ x Z (Z/q*X^L) (U/X^L) Φ →
      Z*(energyOn J f * width q Z U - ε * Real.log X) ≤
        mean q σ (fun χ => ‖primeSum f x Z J χ‖^2) := by
  obtain ⟨L,hL,hl,hw⟩ := choose_width hδ he (energyOn_nonneg J f)
  have hj := zero_lt_one.trans_le hJ
  obtain ⟨Φ,hΦ,_,he'⟩ := approximate_cutoff hj hf (show 0 < ε/8 by positivity)
  refine ⟨L,Φ,hL,hΦ,?_⟩
  filter_upwards [hw,h Φ hΦ L hL] with X hw hm q Z U x g ha h4 σ hc
  have hp := hm g (ha.gap hl hw.1) le_rfl h4 σ
  have ht := main_project hj.le hf hΦ hp hc
  refine le_trans ?_ ht
  exact (mul_le_mul_of_nonneg_left (hw.2 ha _ he') ha.Zpos.le).trans_eq (by ring)

theorem UniformTwists.lower (h : UniformTwists)
    (hJ : 1 ≤ J) (hf : BoundedVariationOn f (Set.Icc 0 J)) (hδ : 0 < δ) (he : 0 < ε) :
    ∃ (L : ℝ) (Φ : 𝓢(ℝ, ℂ)), 0 < L ∧ Cutoff Φ J ∧
      ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z U x : ℝ}, Grid x Z J (2*X) → Admissible q X Z U δ →
      q % 4 ≠ 2 → ∀ σ : Sign,
      CostAt q σ x Z (Z/q*X^L) (U/X^L) Φ →
      Z*(energyOn J f * width q Z U - ε * Real.log X) ≤
        mean q σ (fun χ => ‖primeSum f x Z J χ‖^2) :=
  conditional_lower hJ hf hδ he fun _ hΦ _ hL => h.main hJ hf hΦ hL

theorem Cutoff.negative (h : Cutoff Φ J) : ∀ t ≤ 0, Φ t = 0 := by
  intro t ht
  exact Classical.byContradiction fun hh => (h t hh).1.not_ge ht

theorem cost_initial (hL : 0 < L) (hΦ : Cutoff Φ J) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {U : ℝ}, Admissible q X X U δ → q % 4 ≠ 2 →
      ∀ σ, CostAt q σ 0 X (X/q*X^L) (U/X^L) Φ := by
  filter_upwards [cost_power Φ hΦ.negative hL (half_pos hL)] with X h q U ha h4 σ
  have hx := ha.Xpos
  have hh : U/X^L ≤ Real.sqrt X * X^(-L) := by
    rw [Real.rpow_neg hx.le,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right ha.upper_sqrt (by positivity)
  unfold CostAt
  simp only [testSum_zero]
  by_cases hp : X/q*X^L ≤ U/X^L
  · have ht := h σ ha.pos ha.below h4 le_rfl hp hh
    apply ht.trans
    rw [mul_add, ← mul_assoc]
    have hn : X^(-L+L/2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ha.height_one (by linarith)
    exact add_le_add_right (mul_le_of_le_one_right hx.le hn) _
  · have he : band (X/q*X^L) (U/X^L) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun l hl => ?_
      have hu := ha.upper
      have hh := ((mem_band (by positivity) _).mp hl).1
      exact hp (hh.1.trans hh.2)
    simp [he,test,testWeight,mean,bandMass,hx.le]

end Mixed

end
end PrimeVariance
