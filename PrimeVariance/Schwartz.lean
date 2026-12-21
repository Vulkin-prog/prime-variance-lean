module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import PrimeVariance.Phase
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scaling and integer samples of Schwartz functions -/

open Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Topology
noncomputable section
namespace PrimeVariance
namespace Smooth
@[expose] public section

def reflect (W : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) W

@[simp] theorem reflect_apply (W : 𝓢(ℝ, ℂ)) (x : ℝ) : reflect W x = W (-x) := rfl

def conjugate (W : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap W

@[simp] theorem conjugate_apply (W : 𝓢(ℝ, ℂ)) (x : ℝ) : conjugate W x = conj (W x) := rfl

def dilate (W : 𝓢(ℝ, ℂ)) {a : ℝ} (ha : a ≠ 0) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ ℝ a ha).toContinuousLinearEquiv W

@[simp] theorem dilate_apply (W : 𝓢(ℝ, ℂ)) {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    dilate W ha x = W (a * x) := rfl

theorem fourier_dilate (W : 𝓢(ℝ, ℂ)) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    𝓕 (dilate W ha.ne') y = (↑(a⁻¹) : ℂ) * 𝓕 W (y / a) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe W, Real.fourier_eq,
    Real.fourier_eq, ← Complex.real_smul, ← abs_of_pos (inv_pos.mpr ha),
    ← Measure.integral_comp_mul_left]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [dilate_apply, Real.inner_apply, Real.inner_apply,
    show a * x * (y / a) = x * y by field_simp]

theorem summable_grid (W : 𝓢(ℝ, ℂ)) : Summable fun n : ℤ => W n := by
  apply summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
  simpa only [Real.norm_eq_abs, Function.comp_def] using
    (W.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite

theorem summable_scaled (W : 𝓢(ℝ, ℂ)) {H : ℝ} (hH : H ≠ 0) :
    Summable fun n : ℤ => W (n / H) := by
  simpa only [dilate_apply, div_eq_mul_inv, mul_comm] using
    summable_grid (dilate W (inv_ne_zero hH))

theorem summable_twisted (W : 𝓢(ℝ, ℂ)) {H : ℝ} (hH : H ≠ 0) (f : ℤ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) : Summable fun n : ℤ => f n * W (n / H) := by
  refine Summable.of_norm_bounded (summable_scaled W hH).norm fun n => ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hf n) (norm_nonneg _)).trans_eq (one_mul _)

/-- A scaled Poisson formula expressed with the additive convention of §2. -/
theorem poisson (W : 𝓢(ℝ, ℂ)) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∑' k : ℤ, W (a * (x + k)) =
      ∑' j : ℤ, ((a⁻¹ : ℝ) : ℂ) * 𝓕 W (j / a) * phase (j * x) := by
  have h := (dilate W ha.ne').tsum_eq_tsum_fourier x
  simp only [dilate_apply, fourier_dilate W ha] at h
  refine h.trans (tsum_congr fun j => ?_)
  rw [AddCircle.fourier_coe_apply, phase, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_one, div_one]
  ring_nf

end
end Smooth
end PrimeVariance
