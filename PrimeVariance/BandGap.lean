module

public import PrimeVariance.Hybrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One admissible band for both interval problems -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

/-- Height X, length parameter Z and slack H at both ends of the band. -/
structure Gap (q : ℕ) (X Z H P₀ P : ℝ) : Prop where
  pos : 0 < q
  below : (q : ℝ) ≤ Z
  height : Z ≤ X
  slack : 6 ≤ H
  low : Z/q * H ≤ P₀
  ordered : P₀ ≤ P
  high : X * (P*H)^2 ≤ q * Z

variable {q : ℕ} {X Z H P₀ P R : ℝ}

namespace Gap

variable (h : Gap q X Z H P₀ P)
include h

theorem qpos : (0 : ℝ) < q := Nat.cast_pos.mpr h.pos
theorem Zpos : 0 < Z := h.qpos.trans_le h.below
theorem Xpos : 0 < X := h.Zpos.trans_le h.height
theorem Hge : 1 ≤ H := (by norm_num : (1:ℝ) ≤ 6).trans h.slack
theorem Hpos : 0 < H := zero_lt_one.trans_le h.Hge
theorem Yge : 1 ≤ Z/q := (one_le_div h.qpos).mpr h.below
theorem P₀ge : 1 ≤ P₀ := (one_le_mul_of_one_le_of_one_le h.Yge h.Hge).trans h.low
theorem Pge : 1 ≤ P := h.P₀ge.trans h.ordered
theorem Ple : P*H ≤ q := by
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  have he : (P*H)^2 ≤ q := by
    apply le_of_mul_le_mul_left _ h.Xpos
    exact h.high.trans ((mul_le_mul_of_nonneg_left h.height (Nat.cast_nonneg _)).trans_eq (mul_comm _ _))
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast h.pos
  exact he.trans (le_self_pow₀ hq (by decide : 2 ≠ 0))

theorem diagonal : X*H ≤ q*Z := by
  have hh : H ≤ P*H := le_mul_of_one_le_left h.Hpos.le h.Pge
  exact (mul_le_mul_of_nonneg_left (hh.trans
    (le_self_pow₀ (h.Hge.trans hh) (by decide : 2 ≠ 0))) h.Xpos.le).trans h.high

theorem combined : Real.sqrt X * P * Real.sqrt (Z/q) * H ≤ Z := by
  have hq := h.qpos
  have hx := h.Xpos
  have hz := h.Zpos
  apply le_of_sq_le_sq _ hz.le
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt (by positivity)]
  have he := mul_le_mul_of_nonneg_right h.high (show (0:ℝ) ≤ Z/q by positivity)
  convert he using 1
  · ring
  · field_simp

theorem width : 6*(Z/q) ≤ P := by
  have hz := h.Zpos
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h.slack (by positivity)).trans (h.low.trans h.ordered)

theorem upper : P ≤ 2*X := by
  have hx := h.Xpos
  have hp := zero_le_one.trans h.Pge
  exact ((le_mul_of_one_le_right hp h.Hge).trans h.Ple).trans
    ((h.below.trans h.height).trans (by linarith))

end Gap

theorem gap_full (hq : 0 < q) (hqX : (q : ℝ) ≤ X) (hH : 6 ≤ H)
    (hl : X/q*H ≤ P₀) (h : P₀ ≤ P) (hu : P*H ≤ Real.sqrt q) :
    Gap q X X H P₀ P := by
  have hx := (Nat.cast_pos.mpr hq).trans_le hqX
  have hh : 0 < H := by linarith
  have hp : 0 ≤ P := (by positivity : 0 ≤ X/q*H).trans (hl.trans h)
  refine ⟨hq,hqX,le_rfl,hH,hl,h,?_⟩
  have he := pow_le_pow_left₀ (by positivity) hu 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at he
  exact (mul_le_mul_of_nonneg_left he hx.le).trans_eq (mul_comm _ _)

/-- It suffices that R³ ≥ XZ and R ≤ q. -/
theorem gap_short (hq : 0 < q) (hqZ : (q : ℝ) ≤ Z) (hz : Z ≤ X)
    (hH : 6 ≤ H) (hR : 0 < R) (hR' : R^3 ≥ X*Z) (hRq : R ≤ q)
    (hl : Z/q*H ≤ P₀) (h : P₀ ≤ P) (hu : P*H ≤ Z/R) :
    Gap q X Z H P₀ P := by
  have hz' := (Nat.cast_pos.mpr hq).trans_le hqZ
  have hx := hz'.trans_le hz
  have hh : 0 < H := by linarith
  have hp : 0 ≤ P := (by positivity : 0 ≤ Z/q*H).trans (hl.trans h)
  refine ⟨hq,hqZ,hz,hH,hl,h,?_⟩
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) hx.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hRq hz'.le)
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (show X*Z^2 = (X*Z)*Z by ring).le.trans
    ((mul_le_mul_of_nonneg_right hR' hz'.le).trans_eq (by ring))

end Mixed

end
end PrimeVariance
