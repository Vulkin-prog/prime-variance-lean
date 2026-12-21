module

public import PrimeVariance.SmoothPrefix
public import PrimeVariance.Translation
public import PrimeVariance.Regular
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform control of the Fourier side of a translated cutoff -/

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

open Smooth

def wave (u x : ℝ) : ℂ := Real.fourierChar (-(u*x))

def rate (u : ℝ) : ℂ := -(u:ℂ) * (2 * Real.pi * Complex.I)

@[simp] theorem wave_norm (u x : ℝ) : ‖wave u x‖ = 1 := Circle.norm_coe _

theorem rate_bound (u : ℝ) : ‖rate u‖ ≤ 8*|u| := by
  simp only [rate,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
    mul_one,Complex.norm_ofNat,abs_of_pos Real.pi_pos]
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg u)]

theorem rate_difference (u v : ℝ) : ‖rate u-rate v‖ ≤ 8*|u-v| := by
  rw [show rate u-rate v = rate (u-v) by unfold rate; push_cast; ring]
  exact rate_bound _

theorem wave_derivative (u x : ℝ) : HasDerivAt (wave u) (wave u x * rate u) x := by
  have hd : HasDerivAt (fun y : ℝ => -(u*y)) (-u) x := by
    simpa [Pi.neg_def] using ((hasDerivAt_id' x).const_mul u).neg
  convert (Real.hasDerivAt_fourierChar (-(u*x))).scomp x hd using 1
  all_goals try rfl
  simp only [wave,rate,Complex.real_smul,Complex.ofReal_neg]
  ring

theorem wave_diff (u v x : ℝ) : ‖wave u x - wave v x‖ ≤ 8*|x| * |u-v| := by
  rw [show wave u x = wave x u by unfold wave; rw [mul_comm],
      show wave v x = wave x v by unfold wave; rw [mul_comm]]
  exact Exc.diff_bound (wave_derivative x)
    (fun t => by rw [norm_mul,wave_norm,one_mul]; exact rate_bound _) u v

def data (W : 𝓢(ℝ, ℂ)) (u x : ℝ) := deriv (⇑(𝓕 W : 𝓢(ℝ,ℂ))) x + rate u * 𝓕 W x

theorem fourier_deriv (W : 𝓢(ℝ, ℂ)) (u x : ℝ) :
    HasDerivAt (⇑(𝓕 (shift W u) : 𝓢(ℝ,ℂ))) (wave u x * data W u x) x := by
  have he : ⇑(𝓕 (shift W u) : 𝓢(ℝ,ℂ)) = fun x => wave u x * 𝓕 W x := by
    ext x
    rw [fourier_shift, Circle.smul_def, smul_eq_mul]
    rfl
  rw [he]
  convert (wave_derivative u x).mul ((𝓕 W).hasDerivAt x) using 1
  unfold data
  ring

structure Decay (W : 𝓢(ℝ, ℂ)) (A : ℝ) : Prop where
  nn : 0 ≤ A
  value : ∀ x : ℝ, (1+|x|)^5 * ‖𝓕 W x‖ ≤ A
  slope : ∀ x : ℝ, (1+|x|)^5 * ‖deriv (⇑(𝓕 W : 𝓢(ℝ,ℂ))) x‖ ≤ A

theorem decay (W : 𝓢(ℝ, ℂ)) : ∃ A, Decay W A := by
  let c (U : 𝓢(ℝ,ℂ)) := (2 : ℝ)^5 * ((Iic ((5,0) : ℕ × ℕ)).sup fun m =>
    SchwartzMap.seminorm ℝ m.1 m.2) U
  have h (U : 𝓢(ℝ,ℂ)) (x : ℝ) : (1+|x|)^5 * ‖U x‖ ≤ c U := by
    simpa only [Real.norm_eq_abs,norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5,0)) le_rfl le_rfl U x
  let V := SchwartzMap.derivCLM ℂ ℂ (𝓕 W)
  refine ⟨max (c (𝓕 W)) (c V), ⟨?_,fun x => (h _ x).trans (le_max_left _ _),fun x => ?_⟩⟩
  · exact (le_max_left _ _).trans' ((h (𝓕 W) 0).trans' (by positivity))
  · simpa only [V,SchwartzMap.derivCLM_apply] using (h V x).trans (le_max_right (c (𝓕 W)) _)


theorem Decay.data_bound (h : Decay W A) {u : ℝ} (hu : |u| ≤ 2) (x : ℝ) :
    (1+|x|)^5 * ‖data W u x‖ ≤ 17*A := by
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [norm_mul,mul_add,mul_left_comm _ ‖rate u‖]
  apply (add_le_add (h.slope x) (mul_le_mul
    (show ‖rate u‖ ≤ 16 by linarith [rate_bound u]) (h.value x) (by positivity)
    (by norm_num))).trans
  linarith

theorem Decay.shift_bound (h : Decay W A) {u : ℝ} (hu : |u| ≤ 2) (x : ℝ) :
    (1+|x|)^4 * ‖deriv (⇑(𝓕 (shift W u) : 𝓢(ℝ,ℂ))) x‖ ≤ 17*A := by
  rw [(fourier_deriv W u x).deriv,norm_mul,wave_norm,one_mul]
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg x)) (by decide : 4 ≤ 5))
    (norm_nonneg _)).trans (h.data_bound hu x)

theorem Decay.shift_diff (h : Decay W A) {u : ℝ} (hu : |u| ≤ 2) (v x : ℝ) :
    (1+|x|)^4 * ‖deriv (⇑(𝓕 (shift W u - shift W v) : 𝓢(ℝ,ℂ))) x‖ ≤ 144*A*|u-v| := by
  rw [FourierTransform.fourier_sub]
  have he := ((fourier_deriv W u x).sub (fourier_deriv W v x)).deriv
  change deriv (⇑(𝓕 (shift W u) - 𝓕 (shift W v) : 𝓢(ℝ,ℂ))) x = _ at he
  rw [he,show wave u x*data W u x - wave v x*data W v x =
    (wave u x-wave v x)*data W u x + wave v x*((rate u-rate v)*𝓕 W x) by unfold data; ring]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  rw [mul_add,norm_mul,norm_mul,wave_norm,one_mul,norm_mul]
  have h₁ := h.data_bound hu x
  have hw : ‖wave u x-wave v x‖ ≤ 8*(1+|x|) * |u-v| :=
    (wave_diff u v x).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have h₂ : (1+|x|)^4 * ‖𝓕 W x‖ ≤ A :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg x)) (by decide : 4 ≤ 5))
      (norm_nonneg _)).trans (h.value x)
  calc
    _ ≤ (1+|x|)^4 * (8*(1+|x|) * |u-v| * ‖data W u x‖) +
        (1+|x|)^4 * (8*|u-v| * ‖𝓕 W x‖) := by
      gcongr
      exact rate_difference _ _
    _ = 8*|u-v| * ((1+|x|)^5 * ‖data W u x‖) + 8*|u-v| * ((1+|x|)^4 * ‖𝓕 W x‖) := by ring
    _ ≤ 8*|u-v| * (17*A) + 8*|u-v| * A := by gcongr
    _ = _ := by ring

end Vaughan

end
end PrimeVariance
