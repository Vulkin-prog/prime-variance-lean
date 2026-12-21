module

public import PrimeVariance.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Keeping most of the band under induction of characters -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

variable {X Z U V δ ε γ : ℝ} {q d : ℕ}

namespace Admissible

variable (h : Admissible q X Z U δ)
include h

theorem upper_le : U ≤ Z := h.upper_sqrt.trans
  (Real.sqrt_le_self_iff.mpr (Or.inr ((show (1:ℝ) ≤ q by exact_mod_cast h.pos).trans h.below)))

theorem width_log : width q Z U ≤ Real.log q := by
  have hq := h.qpos
  have hz := h.Zpos
  have hu := h.upper
  exact Real.log_le_log (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (h.upper_le.trans_eq (by field_simp)))

theorem width_pos (hd : 0 < δ) (hx : 1 < X) : 0 < width q Z U :=
  (mul_pos hd (Real.log_pos hx)).trans_le h.wide

theorem below_cutoff (hx : 1 < X) (hγ : γ < δ) :
    1 < (q:ℝ)/X^γ := by
  have hx' := h.Xpos
  apply (one_lt_div (by positivity)).mpr
  apply (Real.log_lt_log_iff (by positivity) h.qpos).mp
  rw [Real.log_rpow hx']
  exact (mul_lt_mul_of_pos_right hγ (Real.log_pos hx)).trans_le (h.wide.trans h.width_log)

theorem sqrt_bound (hd : 0 < δ) : Real.sqrt X ≤ Z := by
  have hz := h.Zpos
  have hq := h.qpos
  have hu := h.upper
  have h₀ : 0 ≤ width q Z U :=
    (mul_nonneg hd.le (Real.log_nonneg h.height_one)).trans h.wide
  have h₁ : 1 ≤ U / (Z/q) := (Real.log_nonneg_iff (by positivity)).mp h₀
  have h₂ : 1 ≤ U := ((one_le_div hq).mpr h.below).trans ((one_le_div (by positivity)).mp h₁)
  apply (Real.sqrt_le_iff).mpr
  exact ⟨hz.le,(le_mul_of_one_le_right h.Xpos.le (one_le_pow₀ h₂)).trans
    (h.cost.trans ((mul_le_mul_of_nonneg_right h.below hz.le).trans_eq (sq Z).symm))⟩

theorem retain (hd : 0 < d) (hdq : d ≤ q) (hb : q/X^γ ≤ d) (hγ : 3*γ ≤ δ) :
    ∃ V, Admissible d X Z V (δ/2) ∧
      width q Z U - 3/2*γ*Real.log X ≤ width d Z V := by
  let V := U * Real.sqrt ((d:ℝ)/q)
  have hz := h.Zpos
  have hq := h.qpos
  have hx := h.Xpos
  have hu := h.upper
  have hv : 0 < V := by unfold V; positivity
  have he : X*V^2 ≤ d*Z := by
    unfold V
    rw [mul_pow,Real.sq_sqrt (by positivity),← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h.cost (by positivity :
      0 ≤ (d:ℝ)/q)).trans_eq (by field_simp)
  have hl := Real.log_le_log (by positivity) hb
  rw [Real.log_div hq.ne' (by positivity),Real.log_rpow hx] at hl
  have hw : width q Z U - 3/2*γ*Real.log X ≤ width d Z V := by
    unfold width
    simp only [Real.log_div hu.ne' (by positivity : Z/q ≠ 0),
      Real.log_div hv.ne' (by positivity : Z/d ≠ 0),
      Real.log_div hz.ne' hq.ne',Real.log_div hz.ne' (by positivity : (d:ℝ) ≠ 0)]
    unfold V
    rw [Real.log_mul hu.ne' (by positivity),Real.log_sqrt (by positivity),
      Real.log_div (by positivity) hq.ne']
    linarith
  refine ⟨V,⟨hd,(Nat.cast_le.mpr hdq).trans h.below,h.height,hv,he,?_⟩,hw⟩
  apply le_trans _ hw
  linarith [h.wide,mul_le_mul_of_nonneg_right hγ (Real.log_nonneg h.height_one)]

end Admissible

end Mixed

end
end PrimeVariance
