module

public import PrimeVariance.MainPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Retaining the logarithmic width after approximation -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open MeasureTheory
open scoped SchwartzMap

/-- U is the upper scale before shrinking the two ends of the band. -/
def width (q : ℕ) (Z U : ℝ) := Real.log (U / (Z/q))

structure Admissible (q : ℕ) (X Z U δ : ℝ) : Prop where
  pos : 0 < q
  below : (q : ℝ) ≤ Z
  height : Z ≤ X
  upper : 0 < U
  cost : X*U^2 ≤ q*Z
  wide : δ*Real.log X ≤ width q Z U

variable {X Z U L δ ε C D E : ℝ} {q : ℕ}

namespace Admissible
variable (h : Admissible q X Z U δ)
include h

theorem qpos : 0 < (q:ℝ) := Nat.cast_pos.mpr h.pos
theorem Zpos : 0 < Z := h.qpos.trans_le h.below
theorem Xpos : 0 < X := h.Zpos.trans_le h.height
theorem height_one : 1 ≤ X :=
  (show (1:ℝ) ≤ q by exact_mod_cast h.pos).trans (h.below.trans h.height)

theorem upper_sqrt : U ≤ Real.sqrt Z := by
  apply (Real.le_sqrt h.upper.le h.Zpos.le).mpr
  apply le_of_mul_le_mul_left _ h.Xpos
  exact h.cost.trans (mul_le_mul_of_nonneg_right (h.below.trans h.height) h.Zpos.le)

theorem width_le : width q Z U ≤ Real.log X := by
  have hq := h.qpos
  have hu := h.upper
  have hz := h.Zpos
  have hz₁ := (show (1:ℝ) ≤ q by exact_mod_cast h.pos).trans h.below
  apply Real.log_le_log (by positivity)
  exact (div_le_self hu.le ((one_le_div hq).mpr h.below)).trans
    ((h.upper_sqrt.trans (Real.sqrt_le_self_iff.mpr (Or.inr hz₁))).trans h.height)

theorem band_log (L : ℝ) :
    Real.log (U/X^L / (Z/q*X^L)) = width q Z U - 2*L*Real.log X := by
  have hq := h.qpos
  have hu := h.upper
  have hz := h.Zpos
  have hx := h.Xpos
  unfold width
  rw [Real.log_div (by positivity) (by positivity),Real.log_div hu.ne' (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow hx,Real.log_div hu.ne' (by positivity)]
  ring

theorem gap (hl : 2*L ≤ δ) (ht : 6 ≤ X^L) :
    Gap q X Z (X^L) (Z/q*X^L) (U/X^L) := by
  have hq := h.qpos
  have hu := h.upper
  have hz := h.Zpos
  have hx := h.Xpos
  refine ⟨h.pos,h.below,h.height,ht,le_rfl,?_,?_⟩
  · have hh := (mul_le_mul_of_nonneg_right hl (Real.log_nonneg h.height_one)).trans h.wide
    have hg : 0 ≤ Real.log (U/X^L / (Z/q*X^L)) := by rw [h.band_log]; exact sub_nonneg.mpr hh
    exact (one_le_div (by positivity)).mp ((Real.log_nonneg_iff (by positivity)).mp hg)
  · rw [div_mul_cancel₀ _ (by positivity)]
    exact h.cost

end Admissible

/-- Only one fixed cutoff and one fixed positive power loss are used for
a prescribed error. This assertion is uniform in all four moving scales. -/
theorem choose_width (hd : 0 < δ) (he : 0 < ε) (hE : 0 ≤ E) :
    ∃ L : ℝ, 0 < L ∧ 2*L ≤ δ ∧
      ∀ᶠ X : ℝ in atTop, 6 ≤ X^L ∧ ∀ {q : ℕ} {Z U : ℝ}, Admissible q X Z U δ →
      ∀ D : ℝ, D ≤ ε/8 →
        E * width q Z U - ε * Real.log X ≤
          bandMass (band (Z/q*X^L) (U/X^L)) * (E-D) - 5 := by
  obtain ⟨C,hC,hc⟩ := band_asymptotic
  let L := min (δ/2) (ε/(8*(E+1)))
  have hL : 0 < L := lt_min (by positivity) (by positivity)
  have hl : 2*L ≤ δ := by have : L ≤ δ/2 := min_le_left _ _; linarith
  have hle : 2*L*E ≤ ε/4 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 8*(E+1))).mp
      (show L ≤ ε/(8*(E+1)) from min_le_right _ _)
    linarith
  refine ⟨L,hL,hl,?_⟩
  filter_upwards [(tendsto_rpow_atTop hL).eventually (eventually_ge_atTop 6),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop C),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((C*E+5)/(ε/2)))]
    with X h₁ h₂ h₃
  refine ⟨h₁,?_⟩
  intro q Z U h D hD
  have ha := h.gap hl h₁
  have hb := hc ha.P₀ge ha.ordered
  rw [h.band_log] at hb
  let M := bandMass (band (Z/q*X^L) (U/X^L))
  have hm : 0 ≤ M := bandMass_nonneg _
  have hx := Real.log_nonneg h.height_one
  have hM : M ≤ 2*Real.log X := by
    unfold M
    linarith [(abs_le.mp hb).2,h.width_le,mul_nonneg hL.le hx]
  have h₄ : M*D ≤ 2*Real.log X*(ε/8) :=
    (mul_le_mul_of_nonneg_left hD hm).trans (mul_le_mul_of_nonneg_right hM (by positivity))
  have h₅ := mul_le_mul_of_nonneg_right (abs_le.mp hb).1 hE
  have h₆ := mul_le_mul_of_nonneg_right hle hx
  have h₇ := (div_le_iff₀ (by positivity)).mp h₃
  unfold M at h₄
  linarith only [h₄,h₅,h₆,h₇]

end Mixed

end
end PrimeVariance
