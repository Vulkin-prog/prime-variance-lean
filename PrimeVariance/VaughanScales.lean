module

public import PrimeVariance.RectangleCosts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scale inequalities below the cube root -/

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

/-- T is the ambient length, Z its cube root, Δ the outer divisor, and
Y the length before multiplying by Δ. R is the desired saving. -/
structure Scales (T Z Y S E Δ R : ℝ) : Prop where
  cube : Z^3 = T
  unit : 1 ≤ R
  shift : 1 ≤ Y
  fixed : 1 ≤ E
  divides : E ≤ Δ
  lower : 1 ≤ S
  endpoint : Y*S^2*R^12 ≤ T

def target (T S E Δ R : ℝ) := T*S*Δ*E/R
def boxBound (K T S E Δ R : ℝ) := K^8*√T*S*Δ*E/R
def pointBound (K S E : ℝ) := K^2*√(S*E)
def space (S E : ℝ) := S^2*E

namespace Scales
variable (h : Scales T Z Y S E Δ R)
include h

theorem rpos : 0 < R := zero_lt_one.trans_le h.unit
theorem epos : 0 < E := zero_lt_one.trans_le h.fixed
theorem ypos : 0 < Y := zero_lt_one.trans_le h.shift
theorem spos : 0 < S := zero_lt_one.trans_le h.lower
theorem done : 1 ≤ Δ := h.fixed.trans h.divides
theorem dpos : 0 < Δ := zero_lt_one.trans_le h.done
theorem yone : 1 ≤ Y*R^8 := one_le_mul_of_one_le_of_one_le h.shift (one_le_pow₀ h.unit)
theorem zone : 1 ≤ Z := by
  have ht := (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h.shift (one_le_pow₀ (n := 2) h.lower))
    (one_le_pow₀ h.unit)).trans h.endpoint
  apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
  rw [h.cube,one_pow]
  exact ht
theorem zpos : 0 < Z := zero_lt_one.trans_le h.zone
theorem tone : 1 ≤ T := h.cube ▸ one_le_pow₀ h.zone
theorem tpos : 0 < T := zero_lt_one.trans_le h.tone
/-- The extra constraint on Y is needed only in the paired range,
where it follows from the endpoint inequality. -/
theorem room (hs : Z ≤ S*R^2) : Y*R^8 ≤ Z := by
  have := h.zpos
  have := h.rpos
  have := h.ypos
  apply (mul_le_mul_iff_left₀ (show 0 < Z^2 by positivity)).mp
  calc
    _ ≤ Y*R^8*(S*R^2)^2 := by gcongr
    _ = Y*S^2*R^12 := by ring
    _ ≤ T := h.endpoint
    _ = Z*Z^2 := by rw [← h.cube]; ring

theorem height (hu : 0 < U) (hz : U ≤ Z) : Z^2 ≤ T/U := by
  rw [le_div_iff₀ hu]
  exact (mul_le_mul_of_nonneg_left hz (sq_nonneg _)).trans_eq (by rw [← h.cube]; ring)
theorem capacity : 1 ≤ space S E := one_le_mul_of_one_le_of_one_le
  (one_le_pow₀ h.lower) h.fixed
theorem tariff : √(S*E) ≤ space S E :=
  (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_mul_of_one_le_of_one_le h.lower h.fixed))).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ h.lower (by decide : 2 ≠ 0)) h.epos.le)
theorem target_pos : 0 < target T S E Δ R := by
  have := h.tpos
  have := h.spos
  have := h.epos
  have := h.dpos
  have := h.rpos
  unfold target
  positivity
theorem box_nonneg (K : ℝ) : 0 ≤ boxBound K T S E Δ R := by
  have := h.spos
  have := h.epos
  have := h.dpos
  have := h.rpos
  unfold boxBound
  positivity

theorem medium_linear (hs : S*R^2 ≤ Z) :
    Z*(S*E)*(space S E) ≤ target T S E Δ R := by
  have hr := h.rpos
  have hd := h.dpos
  have he := h.epos
  have hz := h.zpos
  have h₀ := h.spos
  have h₁ : S^2*R ≤ Z^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hs 2)
    rw [mul_pow,← pow_mul]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ h.unit (by decide : 2*2 ≠ 0)) (sq_nonneg _)
  rw [target,le_div_iff₀ hr]
  calc
    _ = Z*S*E*(S^2*R)*E := by unfold space; ring
    _ ≤ Z*S*E*Z^2*Δ := by have := h.divides; gcongr
    _ = _ := by rw [← h.cube]; ring

theorem medium_box (hs : S*R^2 ≤ Z) (hl : R^2 ≤ S)
    (_hn : 1 ≤ N) (hm : N ≤ M) (hu : M ≤ T/Z) (hp : M*N ≤ T) :
    (M+space S E)*(N+space S E)*R^2 ≤ 4*T*S*E*Δ^2 := by
  have hr := h.rpos
  have hd := h.dpos
  have he := h.epos
  have hz := h.zpos
  have h₀ := h.spos
  have ht := h.tpos
  have hw : M ≤ Z^2 := hu.trans_eq (by rw [← h.cube]; field_simp)
  have he' := h.fixed
  have hd' := h.done
  have h₁ : M*N*R^2 ≤ T*S*E*Δ^2 := by
    have hc : M*N*R^2 ≤ T*S := mul_le_mul hp hl (sq_nonneg _) ht.le
    exact hc.trans ((le_mul_of_one_le_right (by positivity) he').trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd')))
  have h₂ : M*space S E*R^2 ≤ T*S*E*Δ^2 := by
    calc
      _ = M*(S*R^2)*S*E := by unfold space; ring
      _ ≤ Z^2*Z*S*E := by gcongr
      _ = T*S*E := by rw [← h.cube]; ring
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hd')
  have h₃ : N*space S E*R^2 ≤ T*S*E*Δ^2 :=
    le_trans (by have := h.capacity; gcongr) h₂
  have h₄ : space S E * space S E * R^2 ≤ T*S*E*Δ^2 := by
    have h₅ : S ≤ Z := (le_mul_of_one_le_right h₀.le (one_le_pow₀ h.unit)).trans hs
    have h₆ := h.divides.trans (le_self_pow₀ hd' (by decide : 2 ≠ 0))
    calc
      _ = S^2*(S*R^2)*S*E*E := by unfold space; ring
      _ ≤ Z^2*Z*S*E*Δ^2 := by gcongr
      _ = _ := by rw [← h.cube]; ring
  linarith
end Scales

end Vaughan


end
end PrimeVariance
