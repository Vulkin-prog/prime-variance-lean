module

public import PrimeVariance.ShiftCost
public import PrimeVariance.Individual
public import PrimeVariance.Hybrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The same lower bound at every admissible origin -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open MeasureTheory
open scoped SchwartzMap

variable {X J L x Z U P₀ P δ ε : ℝ} {q : ℕ} {σ : Sign} {f : ℝ → ℂ} {Φ : 𝓢(ℝ, ℂ)}

theorem cost_translated (hL : 0 < L) (hΦ : Cutoff Φ 1) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z U x : ℝ}, Grid x Z 1 (2*X) → Admissible q X Z U δ →
      q % 4 ≠ 2 → ∀ σ, CostAt q σ x Z (Z/q*X^L) (U/X^L) Φ := by
  filter_upwards [Cost.translated_subset hΦ (half_pos hL)] with X h q Z U x g ha h4 σ
  have hx := ha.Xpos
  have hz := ha.Zpos
  have hu := ha.upper
  have hh : U/X^L * X^(L/2) ≤ Real.sqrt Z := by
    calc
      _ ≤ U/X^L * X^L := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ha.height_one (by linarith)) (by positivity)
      _ ≤ _ := by rw [div_mul_cancel₀ _ (by positivity)]; exact ha.upper_sqrt
  have ht : (X^(L/2))^2 = X^L := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  have hg := g.endpt
  unfold CostAt
  by_cases hp : Z/q*X^L ≤ U/X^L
  · have hb := h ha.pos ha.below ha.height h4 g.start (by linarith) (by rwa [ht]) hh
      (s := band (Z/q*X^L) (U/X^L)) (fun _ hl => band_sqfree hl)
      (fun l hl => by rw [ht]; exact ((mem_band (by positivity) l).mp hl).1) σ
    apply hb.trans
    rw [mul_add, ← mul_assoc]
    have hn : X^(-(L/2)/10) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ha.height_one (by linarith)
    exact add_le_add_right (mul_le_of_le_one_right hz.le hn) _
  · have he : band (Z/q*X^L) (U/X^L) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun l hl => ?_
      have hh := ((mem_band (by positivity) _).mp hl).1
      exact hp (hh.1.trans hh.2)
    simp [he,testSum,testAt,testWeight,mean,bandMass,hz.le]

def MovingLower (f : ℝ → ℂ) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z U x : ℝ},
    Grid x Z 1 (2*X) → Admissible q X Z U δ →
    let M := Z*(energyOn 1 f * width q Z U - ε * Real.log X)
    M ≤ liftedMass q (primeSum f x Z 1) ∧ (q%4 ≠ 2 → ∀ σ,
      M ≤ mean q σ (fun χ => ‖primeSum f x Z 1 χ‖^2))

theorem moving_of_pairing (hf : BoundedVariationOn f (Set.Icc 0 1))
    (h : ∀ (Φ : 𝓢(ℝ, ℂ)), Cutoff Φ 1 → ∀ L : ℝ, 0 < L → MainPairing f Φ 1 L) :
    MovingLower f := by
  have hp (δ ε : ℝ) (hd : 0 < δ) (he : 0 < ε) :
      ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z U x : ℝ}, Grid x Z 1 (2*X) → Admissible q X Z U δ →
      q%4 ≠ 2 → ∀ σ, Z*(energyOn 1 f * width q Z U - ε * Real.log X) ≤
        mean q σ (fun χ => ‖primeSum f x Z 1 χ‖^2) := by
    obtain ⟨L,Φ,hL,hΦ,ha⟩ := conditional_lower le_rfl hf hd he h
    filter_upwards [ha, cost_translated (δ := δ) hL hΦ] with X ha' hc q Z U x g hz h4 σ
    exact ha' g hz h4 σ (hc g hz h4 σ)
  intro δ ε hd he
  filter_upwards [hp δ ε hd he,hp (δ/2) (ε/4) (half_pos hd) (by positivity),transfer_range hf hd he]
    with X h₁ h₂ h₃ q Z U x g ha
  exact ⟨h₃ g ha (fun h => h₂ g h),h₁ g ha⟩

theorem UniformTwists.moving (h : UniformTwists)
    (hf : BoundedVariationOn f (Set.Icc 0 1)) : MovingLower f :=
  moving_of_pairing hf fun _ hΦ _ hl => h.main le_rfl hf hΦ hl


end Mixed

end
end PrimeVariance
