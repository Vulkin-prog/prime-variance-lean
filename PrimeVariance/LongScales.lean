module

public import PrimeVariance.VaughanScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scale inequalities in the paired range -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Vaughan

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}

namespace Scales
variable (h : Scales T Z Y S E Δ R)
include h

theorem cube_shift (hs : Z ≤ S*R^2) : Y^3 ≤ T := by
  have he : Y ≤ Z := (le_mul_of_one_le_right h.ypos.le (one_le_pow₀ h.unit)).trans (h.room hs)
  exact (pow_le_pow_left₀ h.ypos.le he 3).trans_eq h.cube

theorem length_cube (hs : Z ≤ S*R^2) : (Y*S)^3*R^18 ≤ T^2 := by
  have hy := h.ypos
  have hr := h.rpos
  apply le_of_sq_le_sq _ (sq_nonneg _)
  exact le_trans (b := (Y*S^2*R^12)^3*Y^3) (le_of_eq (by ring))
    ((mul_le_mul (pow_le_pow_left₀ (by positivity) h.endpoint 3) (h.cube_shift hs)
      (by positivity) (pow_nonneg h.tpos.le _)).trans_eq (by ring))

theorem long_linear (hs : Z ≤ S*R^2) :
    (Y*R^8)*√(S*E) * (space S E * √(Y*Δ)) ≤ target T S E Δ R := by
  have hr := h.rpos
  have hd := h.dpos
  have he := h.epos
  have hz := h.zpos
  have h₀ := h.spos
  have ht := h.tpos
  have hy := h.ypos
  rw [target,le_div_iff₀ hr]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,mul_pow (space S E),Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  calc
    _ = (Y*S)^3*R^18 * S^2*Δ*E^2*E := by unfold space; ring
    _ ≤ T^2 * S^2*Δ*E^2*Δ := by have := h.length_cube hs; have := h.divides; gcongr
    _ = _ := by ring

theorem long_sieve (hs : Z ≤ S*R^2) (hn : 1 ≤ N) (hm : N ≤ M) (hp : M*N ≤ T) :
    N*√(S*E) + space S E ≤ 2*space S E * R^3 := by
  have hr := h.rpos
  have hd := h.dpos
  have he := h.epos
  have hz := h.zpos
  have h₀ := h.spos
  have ht := h.tpos
  have hy := h.ypos
  have h₁ : N^2 ≤ S^3*R^6 := by
    calc
      _ ≤ M*N := by rw [sq]; gcongr
      _ ≤ T := hp
      _ ≤ _ := by rw [← h.cube,show S^3*R^6 = (S*R^2)^3 by ring]; gcongr
  have h₂ : N*√(S*E) ≤ space S E * R^3 := by
    unfold space
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    calc
      _ ≤ (S^3*R^6)*(S*E^2) := by
        have := le_self_pow₀ h.fixed (by decide : 2 ≠ 0)
        gcongr
      _ = _ := by ring
  linarith [le_mul_of_one_le_right (zero_le_one.trans h.capacity)
    (show 1 ≤ R^3 from one_le_pow₀ h.unit)]

theorem long_cost (hu : M ≤ T/(Y*R^8)) : (M+space S E)*Y*R^8 ≤ 2*T*E := by
  have hr := h.rpos
  have ht := h.tpos
  have hy := h.ypos
  have he := h.epos
  have h₁ := ((le_div_iff₀ (by positivity)).mp hu).trans (le_mul_of_one_le_right ht.le h.fixed)
  have he' := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.unit (by decide : 8 ≤ 12))
    (show 0 ≤ Y*S^2 by positivity)).trans h.endpoint
  unfold space
  linarith [mul_le_mul_of_nonneg_right he' he.le]

theorem long_box (hs : Z ≤ S*R^2) (hn : 1 ≤ N) (hm : N ≤ M)
    (hu : M ≤ T/(Y*R^8)) (hp : M*N ≤ T) :
    (M+space S E)*(N*√(S*E)+space S E)*(Y*Δ)*R^2 ≤ 4*T*S^2*E^2*Δ^2 := by
  have hr := h.rpos
  have hd := h.dpos
  have he := h.epos
  have hz := h.zpos
  have h₀ := h.spos
  have ht := h.tpos
  have hy := h.ypos
  have hm' := zero_lt_one.trans_le (hn.trans hm)
  have hc := zero_lt_one.trans_le h.capacity
  calc
    _ ≤ (M+space S E)*(2*space S E*R^3)*(Y*Δ)*R^2 := by
      have := h.long_sieve hs hn hm hp
      gcongr
    _ = (M+space S E)*Y*R^5 * (2*space S E*Δ) := by ring
    _ ≤ 2*T*E * (2*space S E*Δ^2) := by
      have hu' := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.unit (by decide : 5 ≤ 8))
        (show 0 ≤ (M+space S E)*Y by positivity)).trans (h.long_cost hu)
      exact mul_le_mul hu' (mul_le_mul_of_nonneg_left (le_self_pow₀ h.done
        (by decide : 2 ≠ 0)) (by positivity)) (by positivity) (by positivity)
    _ = _ := by unfold space; ring

end Scales

end Vaughan


end
end PrimeVariance
