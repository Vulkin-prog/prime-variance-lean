module

public import PrimeVariance.Test
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Plancherel for the two parity projections -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
namespace Smooth
@[expose] public section

/-- Squared mass on the real line. -/
def energy (W : 𝓢(ℝ, ℂ)) : ℝ := ∫ x : ℝ, ‖W x‖ ^ 2

theorem energy_nonneg (W : 𝓢(ℝ, ℂ)) : 0 ≤ energy W :=
  integral_nonneg fun _ => sq_nonneg _

theorem integrable_sq (W : 𝓢(ℝ, ℂ)) :
    Integrable (fun x => ‖W x‖ ^ 2) := by
  exact (W.memLp ((2 : ℕ) : ENNReal) (by norm_num)).integrable_norm_pow (by decide)

def square (W : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (conjugate W) W

@[simp] theorem square_apply (W : 𝓢(ℝ, ℂ)) (x : ℝ) :
    square W x = ((‖W x‖ ^ 2 : ℝ) : ℂ) := by
  rw [square, SchwartzMap.smulLeftCLM_apply_apply (conjugate W).hasTemperateGrowth,
    smul_eq_mul, conjugate_apply, Complex.conj_mul', Complex.ofReal_pow]

theorem integral_square (W : 𝓢(ℝ, ℂ)) : ∫ x, square W x = (energy W : ℂ) := by
  simp only [square_apply, integral_complex_ofReal, energy]

theorem fourier_reflect (W : 𝓢(ℝ, ℂ)) : 𝓕 (reflect W) = reflect (𝓕 W) := by
  ext x : 1
  rw [reflect_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe W,
    Real.fourier_eq, Real.fourier_eq, ← integral_neg_eq_self]
  simp only [reflect_apply, neg_neg, Real.inner_apply, neg_mul, mul_neg]

theorem fourier_parity (σ : Sign) (W : 𝓢(ℝ, ℂ)) : 𝓕 (parityPart σ W) = G σ W := by
  rw [parityPart, FourierTransform.fourier_add, FourierTransform.fourier_smul, fourier_reflect]
  rfl

theorem G_neg_norm (σ : Sign) (W : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ‖G σ W (-x)‖ = ‖G σ W x‖ := by
  rw [G, parityPart_neg, norm_mul, Sign.norm, one_mul]

theorem energy_G (σ : Sign) (Φ : 𝓢(ℝ, ℂ)) (hΦ : ∀ x ≤ 0, Φ x = 0) :
    energy (G σ Φ) = 2 * energy Φ := by
  have he (x : ℝ) : ‖parityPart σ Φ x‖ ^ 2 = ‖Φ x‖ ^ 2 + ‖reflect Φ x‖ ^ 2 := by
    rcases le_total x 0 with hx | hx
    · simp [hΦ x hx]
    · simp [hΦ (-x) (neg_nonpos.mpr hx)]
  rw [← fourier_parity, energy, SchwartzMap.integral_norm_sq_fourier]
  simp only [he]
  rw [integral_add (integrable_sq Φ) (integrable_sq (reflect Φ)), two_mul, energy]
  simp only [reflect_apply]
  rw [integral_neg_eq_self (fun x => ‖Φ x‖ ^ 2) volume]

end
end Smooth
end PrimeVariance
