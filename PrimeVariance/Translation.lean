module

public import PrimeVariance.Sampling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Translations of the parity test in §11 -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
namespace Smooth
@[expose] public section

/-- Translation to the right by a real T. -/
def shift (W : 𝓢(ℝ, ℂ)) (T : ℝ) : 𝓢(ℝ, ℂ) := W.compSubConstCLM ℂ T

@[simp] theorem shift_apply (W : 𝓢(ℝ, ℂ)) (T x : ℝ) : shift W T x = W (x-T) := rfl

theorem energy_shift (W : 𝓢(ℝ, ℂ)) (T : ℝ) : energy (shift W T) = energy W :=
  integral_sub_right_eq_self (fun x => ‖W x‖^2) T

theorem fourier_shift (W : 𝓢(ℝ, ℂ)) (T v : ℝ) :
    𝓕 (shift W T) v = Real.fourierChar (-(T*v)) • 𝓕 W v := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe W, Real.fourier_eq, Real.fourier_eq,
    ← integral_add_right_eq_self _ T, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [shift_apply, add_sub_cancel_right, Real.inner_apply, Real.inner_apply, add_mul, neg_add,
    AddChar.map_add_eq_mul, Circle.smul_def, Circle.smul_def, Circle.coe_mul, smul_eq_mul, smul_eq_mul]
  ring

theorem autocorrelation (W : 𝓢(ℝ, ℂ)) (v : ℝ) :
    𝓕 (square (𝓕 W)) v = ∫ x, inner ℂ (W x) (shift W v x) := by
  rw [← SchwartzMap.integral_inner_fourier_fourier, SchwartzMap.fourier_coe, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with x
  rw [fourier_shift, Real.inner_apply, mul_comm x v, Circle.smul_def, Circle.smul_def,
    smul_eq_mul, smul_eq_mul, RCLike.inner_apply, square_apply, Complex.ofReal_pow,
    ← Complex.conj_mul']
  ring

theorem norm_fourier_square (W : 𝓢(ℝ, ℂ)) (v : ℝ) :
    ‖𝓕 (square W) v‖ ≤ energy W := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  apply (norm_integral_le_integral_norm _).trans_eq
  simp only [Circle.norm_smul, square_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_pow, abs_norm, energy]

theorem G_shift_bound (σ : Sign) (W : 𝓢(ℝ, ℂ)) (T x : ℝ) :
    ‖G σ (shift W T) x‖ ≤ ‖𝓕 W x‖ + ‖𝓕 W (-x)‖ := by
  rw [G, parityPart_apply]
  apply (norm_add_le _ _).trans_eq
  simp only [fourier_shift, norm_mul, Sign.norm, one_mul, Circle.norm_smul]

theorem G_shift_seminorm (σ : Sign) (W : 𝓢(ℝ, ℂ)) (T : ℝ) (k : ℕ) :
    SchwartzMap.seminorm ℝ k 0 (G σ (shift W T)) ≤ 2*SchwartzMap.seminorm ℝ k 0 (𝓕 W) := by
  rw [two_mul]
  refine SchwartzMap.seminorm_le_bound ℝ _ _ _ (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
    (fun x => ?_)
  rw [norm_iteratedFDeriv_zero]
  apply (mul_le_mul_of_nonneg_left (G_shift_bound _ _ _ _) (by positivity)).trans
  rw [mul_add]
  exact add_le_add ((𝓕 W).norm_pow_mul_le_seminorm ℝ k x)
    (by have he := (𝓕 W).norm_pow_mul_le_seminorm ℝ k (-x); rw [Real.norm_eq_abs,abs_neg,← Real.norm_eq_abs] at he; exact he)


end
end Smooth
end PrimeVariance
