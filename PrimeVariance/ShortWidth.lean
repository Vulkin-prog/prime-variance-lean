module

public import PrimeVariance.Width
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The optimal width from the uniform twist estimate -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

variable {X Z δ : ℝ} {q : ℕ}

/-- The second threshold in the maximum in Theorem 1.5. -/
def cubeThreshold (X Z : ℝ) : ℝ := (X*Z)^(1/3:ℝ)

/-- The threshold R in v1. -/
def shortThreshold (X Z : ℝ) : ℝ := max (X^(3/5:ℝ)) (cubeThreshold X Z)

theorem cubeThreshold_pos (hx : 0 < X) (hz : 0 < Z) : 0 < cubeThreshold X Z := by
  unfold cubeThreshold
  positivity

theorem short_width (hx : 0 < X) (hz : 0 < Z) (hq : 0 < q) :
    width q Z (Real.sqrt (q*Z/X)) = 3/2 * Real.log (q / cubeThreshold X Z) := by
  have hp := cubeThreshold_pos hx hz
  rw [width,Real.log_div (by positivity) (by positivity),Real.log_sqrt (by positivity),
    Real.log_div (by positivity) hx.ne',Real.log_mul (by positivity) hz.ne',
    Real.log_div hz.ne' (by positivity),Real.log_div (by positivity) hp.ne',
    cubeThreshold,Real.log_rpow (by positivity),Real.log_mul hx.ne' hz.ne']
  ring

theorem cube_width (hx : 1 ≤ X) (hz : 0 < Z)
    (hl : cubeThreshold X Z * X^δ ≤ (q:ℝ)) :
    δ*Real.log X ≤ Real.log (q / cubeThreshold X Z) := by
  have hx' := zero_lt_one.trans_le hx
  have ht := cubeThreshold_pos hx' hz
  have hh : X^δ ≤ q / cubeThreshold X Z := (le_div_iff₀ ht).mpr (by rwa [mul_comm])
  simpa only [Real.log_rpow hx'] using Real.log_le_log (by positivity) hh

theorem short_admissible (hd : 0 < δ) (hx : 1 ≤ X) (hq : 0 < q)
    (hl : cubeThreshold X Z * X^δ ≤ (q:ℝ)) (hqz : (q:ℝ) ≤ Z) (hzx : Z ≤ X) :
    Admissible q X Z (Real.sqrt (q*Z/X)) δ := by
  have hz := (Nat.cast_pos.mpr hq).trans_le hqz
  have hx' := zero_lt_one.trans_le hx
  refine ⟨hq,hqz,hzx,by positivity,?_,?_⟩
  · rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hx'.ne']
  · rw [short_width hx' hz hq]
    linarith only [cube_width hx hz hl,mul_nonneg hd.le (Real.log_nonneg hx)]

theorem short_width_le (hd : 0 < δ) (hx : 1 ≤ X) (hz : 0 < Z)
    (hl : shortThreshold X Z * X^δ ≤ (q:ℝ)) :
    cubeThreshold X Z * X^δ ≤ (q:ℝ) ∧
    Real.log (q / shortThreshold X Z) ≤ 3/2 * Real.log (q / cubeThreshold X Z) := by
  have hx' := zero_lt_one.trans_le hx
  have ht := cubeThreshold_pos hx' hz
  have hm : cubeThreshold X Z ≤ shortThreshold X Z := le_max_right _ _
  have hh := (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ X^δ)).trans hl
  have hq : (0:ℝ) < q := lt_of_lt_of_le (by positivity) hh
  have ht' := ht.trans_le hm
  have he := Real.log_le_log (by positivity : 0 < q / shortThreshold X Z)
    (div_le_div_of_nonneg_left hq.le ht hm)
  exact ⟨hh,by linarith only [he,cube_width hx hz hh,mul_nonneg hd.le (Real.log_nonneg hx)]⟩


end Mixed

end
end PrimeVariance
