module

public import PrimeVariance.RootExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The elementary prime weights and their bounds -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}
variable {σ τ : Equiv.Perm (Fin k)}
variable {ι : Type*} {δ : ℝ} {a₁ a₂ b₁ b₂ z t : ℂ}
variable {m : ℕ} [NeZero m] {V : Box k} {i j : Fin k}

def atten (d : ℕ) (s : ℂ) := exp (-s * Real.log d)
def radius (d : ℕ) : ℝ := (√(d : ℝ))⁻¹
def attenHalf (d : ℕ) (s : ℂ) := radius d * atten d s
def attenOne (d : ℕ) (s : ℂ) := atten d s / (d : ℂ)
def localZ (p : ℕ) (s : ℂ) := (1 - attenOne p s)⁻¹

@[simp] theorem atten_zero (p : ℕ) : atten p 0 = 1 := by simp [atten]
@[simp] theorem atten_add (p : ℕ) (s t : ℂ) : atten p (s+t) = atten p s * atten p t := by
  simp only [atten,neg_add,add_mul,Complex.exp_add]
@[simp] theorem atten_conj (p : ℕ) (s : ℂ) : atten p (conj s) = conj (atten p s) := by
  simp only [atten,← Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal]

@[simp] theorem attenHalf_conj (p : ℕ) (s : ℂ) :
    attenHalf p (conj s) = conj (attenHalf p s) := by
  simp only [attenHalf,atten_conj,map_mul,Complex.conj_ofReal]

theorem atten_mul {d e : ℕ} (hd : 0 < d) (he : 0 < e) (s : ℂ) :
    atten (d*e) s = atten d s * atten e s := by
  simp only [atten,Nat.cast_mul,Real.log_mul (by positivity : (d:ℝ) ≠ 0)
    (by positivity : (e:ℝ) ≠ 0),Complex.ofReal_add,mul_add,Complex.exp_add]

theorem norm_atten (d : ℕ) (s : ℂ) : ‖atten d s‖ = Real.exp (-s.re * Real.log d) := by
  simp only [atten,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]

theorem atten_bound (hp : 1 ≤ p) {s : ℂ} (hs : 0 ≤ s.re) : ‖atten p s‖ ≤ 1 := by
  rw [norm_atten,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by simpa using hs)
    (Real.log_nonneg (by exact_mod_cast hp))

theorem atten_diff (hp : 1 ≤ p) {s t : ℂ} (hs : 0 ≤ s.re) (ht : t.re = 0) :
    ‖atten p s - atten p t‖ ≤ 2 * ‖s-t‖ * Real.log p := by
  have hp' : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  have he : ‖atten p t‖ = 1 := by rw [norm_atten,ht]; simp
  by_cases h : ‖s-t‖ * Real.log p ≤ 1
  · have hh : ‖-(s-t) * (Real.log p : ℂ)‖ ≤ 1 := by
      rwa [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp']
    rw [show atten p s - atten p t = (atten p (s-t) - 1) * atten p t by
      rw [sub_mul,one_mul,← atten_add,sub_add_cancel], norm_mul,he,mul_one]
    have hh' := Complex.norm_exp_sub_one_le hh
    rwa [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp',
      ← mul_assoc] at hh'
  · exact (norm_sub_le _ _).trans (by rw [he]; linarith [atten_bound hp hs])

theorem radius_sq (p : ℕ) : radius p ^ 2 = (p:ℝ)⁻¹ := by
  rw [radius,inv_pow,Real.sq_sqrt (by positivity)]

theorem radius_pos (hp : 2 ≤ p) : 0 < radius p := by unfold radius; positivity

theorem radius_small (hp : 2 ≤ p) : radius p ^ 2 ≤ 1/2 := by
  rw [radius_sq,one_div]
  exact (inv_anti₀ (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hp : (2:ℝ) ≤ p))

theorem radius_le (hp : 2 ≤ p) : radius p ≤ 3/4 := by nlinarith [radius_small hp]

theorem radius_mem (hp : 2 ≤ p) : radius p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(radius_pos hp).le,(radius_le hp).trans (by norm_num)⟩

theorem attenHalf_mul (p : ℕ) (s t : ℂ) :
    attenHalf p s * attenHalf p t = attenOne p (s+t) := by
  rw [attenHalf,attenHalf,attenOne,atten_add,mul_mul_mul_comm,← sq,
    ← Complex.ofReal_pow,radius_sq,Complex.ofReal_inv,Complex.ofReal_natCast,div_eq_inv_mul]

theorem half_bound (hp : 2 ≤ p) {s : ℂ} (hs : 0 ≤ s.re) : ‖attenHalf p s‖ ≤ radius p := by
  rw [attenHalf,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (radius_pos hp)]
  exact mul_le_of_le_one_right (radius_pos hp).le (atten_bound (by omega) hs)

theorem one_bound (hp : 2 ≤ p) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖attenOne p s‖ ≤ radius p^2 := by
  rw [attenOne,norm_div,Complex.norm_natCast,radius_sq,← one_div]
  exact div_le_div_of_nonneg_right (atten_bound (by omega) hs) (by positivity)

theorem inv_near_bound {r : ℝ} (hz : ‖z‖ ≤ r) (hr : r < 1) :
    ‖(1-z)⁻¹‖ ≤ (1-r)⁻¹ := by
  have hu : 1-r ≤ ‖1-z‖ := by linarith [norm_sub_norm_le (1:ℂ) z, norm_one (α := ℂ)]
  rw [norm_inv]
  exact inv_anti₀ (sub_pos.mpr hr) hu

theorem one_sub_ne (hz : ‖z‖ < 1) : 1-z ≠ 0 := by
  rintro h
  rw [← sub_eq_zero.mp h,norm_one] at hz
  exact lt_irrefl _ hz

theorem near_sq_bound (hs : δ^2 ≤ 1/2) (hz : ‖z‖ ≤ δ^2) :
    ‖(1-z)⁻¹‖ ≤ 2 := (inv_near_bound (hz.trans hs) (by norm_num)).trans (by norm_num)

theorem localZ_ne (hp : 2 ≤ p) {s : ℂ} (hs : 0 ≤ s.re) : localZ p s ≠ 0 :=
  inv_ne_zero (one_sub_ne ((one_bound hp hs).trans_lt ((radius_small hp).trans_lt (by norm_num))))


end Gaussian

end
end PrimeVariance
