module

public import PrimeVariance.ExceptionalTail
public import PrimeVariance.MixedMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Admissible parameters and counting exponents for exceptional sets -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

namespace Exc

open scoped SchwartzMap
variable {X K P₀ P Q R H : ℝ} {a e u t h N j r d q : ℕ} {S U I : Finset ℕ}
  {b : ℕ → ℂ} {f : ℝ → ℂ} {Φ : 𝓢(ℝ, ℂ)} {c p : Sign}

variable {δ θ ν ε κ γ v τ : ℝ}

/-- The box for Q,P in Theorem 1.3. We will use the estimates for the entire tail Q ≤ q ≤ X. -/
structure Scales (X Q P δ : ℝ) : Prop where
  height : 1 ≤ X
  margin : 0 < δ
  base : X^(1/2+δ) ≤ Q
  stop : Q ≤ X
  low : X/Q * X^δ ≤ P
  high : P ≤ X^(1/2-δ)

namespace Scales
variable (s : Scales X Q P δ)
include s

theorem Xpos : 0 < X := zero_lt_one.trans_le s.height
theorem sqrt : Real.sqrt X ≤ Q := by
  rw [Real.sqrt_eq_rpow]
  exact (Real.rpow_le_rpow_of_exponent_le s.height (le_add_of_nonneg_right s.margin.le)).trans s.base

theorem Qpos : 0 < Q := (Real.sqrt_pos.mpr s.Xpos).trans_le s.sqrt
theorem Pone : 1 ≤ P :=
  (one_le_mul_of_one_le_of_one_le ((one_le_div s.Qpos).mpr s.stop)
    (Real.one_le_rpow s.height s.margin.le)).trans s.low

theorem cap : P * X^δ ≤ Real.sqrt X := by
  have := s.Xpos
  apply (mul_le_mul_of_nonneg_right s.high (by positivity : 0 ≤ X^δ)).trans_eq
  rw [← Real.rpow_add this, sub_add_cancel, Real.sqrt_eq_rpow]

theorem P_le_Q : P ≤ Q :=
  (le_mul_of_one_le_right (zero_le_one.trans s.Pone)
    (Real.one_le_rpow s.height s.margin.le)).trans (s.cap.trans s.sqrt)

theorem ordered (ht : θ ≤ δ) : X/Q * X^θ ≤ P := by
  have := s.Xpos
  have := s.Qpos
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le s.height ht)
    (by positivity)).trans s.low

theorem regime (ht : θ ≤ δ) (hk : κ*16 ≤ θ) (hx : 64 ≤ X^κ)
    (hb : X/Q * X^θ ≤ P₀) (hP : P₀ ≤ P) : Regime X (X^κ) Q P₀ P := by
  have hx' := s.Xpos
  have hq := s.Qpos
  refine ⟨hx,hq,s.stop,?_,hP,?_⟩
  · rw [← Real.rpow_mul_natCast hx'.le, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le s.height hk)
      (by positivity)).trans hb
  · rw [← Real.rpow_mul_natCast hx'.le, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le s.height (hk.trans ht))
      (zero_le_one.trans s.Pone)).trans (s.cap.trans s.sqrt)

theorem count_linear : signalScale P Q ≤ 2*P := by
  have hp := zero_le_one.trans s.Pone
  have h : P^2/Q ≤ P := (div_le_iff₀ s.Qpos).mpr (by
    rw [sq]; exact mul_le_mul_of_nonneg_left s.P_le_Q hp)
  unfold signalScale
  linarith [s.Pone]

theorem count_power (hv : P ≤ X^v) :
    signalScale P Q ≤ 1 + X^(3*v-1) := by
  have hx := s.Xpos
  have hq := s.Qpos
  have hp := zero_lt_one.trans_le s.Pone
  have hz : X ≤ P*Q := (div_le_iff₀ hq).mp (by simpa using s.ordered s.margin.le)
  unfold signalScale
  rw [Real.rpow_sub hx, Real.rpow_one, mul_comm 3, ← Nat.cast_ofNat (R := ℝ) (n := 3), Real.rpow_mul_natCast hx.le]
  apply add_le_add_right
  apply (div_le_div_iff₀ hq hx).mpr
  calc
    _ ≤ P^2 * (P*Q) := by gcongr
    _ = P^3*Q := by ring
    _ ≤ _ := by gcongr

end Scales


/-- Equation (1.8) defining the auxiliary parameter in the published bound. -/
def TauEq (v τ : ℝ) : Prop :=
  τ ∈ Set.Icc (2/3 : ℝ) (4/5) ∧ τ + (6*(1-τ)/(2-τ) - 1/2)*v = 1

def exponent (v τ : ℝ) := 3/2*v + τ - 1

theorem unique_tau (hl : 1/3 ≤ v) (hu : v ≤ 2/5) : ∃! τ, TauEq v τ := by
  let F (t : ℝ) := -2*t^2 + (6-11*v)*t + 10*v-4
  have equ (t : ℝ) (ht : t ∈ Set.Icc (2/3 : ℝ) (4/5)) :
      t + (6*(1-t)/(2-t) - 1/2)*v = 1 ↔ F t = 0 := by
    have hh : 0 < 2-t := by linarith [ht.2]
    unfold F
    field_simp
    constructor <;> intro h <;> linarith
  have hf : Continuous F := by unfold F; fun_prop
  have ha : StrictAntiOn F (Set.Icc (2/3 : ℝ) (4/5)) := by
    intro x hx y hy hxy
    have hh : 0 < 2*(x+y)-6+11*v := by linarith [hx.1,hy.1]
    unfold F
    linarith only [mul_pos (sub_pos.mpr hxy) hh]
  have hb : (0:ℝ) ∈ Set.Icc (F (4/5)) (F (2/3)) := by
    unfold F
    constructor <;> linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (by norm_num : (2/3:ℝ) ≤ 4/5) hf.continuousOn hb
  exact ⟨t,⟨ht,(equ _ ht).mpr he⟩,fun y hy =>
    ha.injOn hy.1 ht (((equ _ hy.1).mp hy.2).trans he.symm)⟩

/-- The uniform count and both specializations requested in the article. -/
structure Count (E : Finset ℕ) (X Q P ν : ℝ) : Prop where
  bound : (E.card:ℝ) ≤ X^ν * signalScale P Q
  linear : (E.card:ℝ) ≤ 2 * P * X^ν
  density : ∀ {v τ : ℝ}, 1/3 ≤ v → v ≤ 2/5 → P ≤ X^v → TauEq v τ →
    (E.card:ℝ) ≤ 2 * X^(exponent v τ + ν)

theorem Scales.count (s : Scales X Q P δ) {E : Finset ℕ}
    (h : (E.card:ℝ) ≤ X^ν * signalScale P Q) : Count E X Q P ν := by
  have := s.Xpos
  refine ⟨h,h.trans ((mul_le_mul_of_nonneg_left s.count_linear
    (by positivity : 0 ≤ X^ν)).trans_eq (mul_comm _ _)),?_⟩
  intro v τ hl hu hp ht
  have he : 3*v-1 ≤ exponent v τ := by unfold exponent; linarith [ht.1.1]
  have hj : 0 ≤ 3*v-1 := by linarith
  have h₁ := Real.one_le_rpow s.height (hj.trans he)
  have h₂ := Real.rpow_le_rpow_of_exponent_le s.height he
  have hf : signalScale P Q ≤ 2*X^(exponent v τ) :=
    (s.count_power hp).trans (by linarith only [h₁,h₂])
  apply h.trans ((mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ X^ν)).trans_eq _)
  rw [Real.rpow_add this]
  ring



end Exc

end Mixed

end
end PrimeVariance
