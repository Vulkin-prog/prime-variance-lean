module

public import PrimeVariance.Energy
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A sampling bound uniform in the size of the step -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
namespace Smooth
@[expose] public section

theorem summable_reciprocal_sq : Summable fun n : ℤ => ((n : ℝ) ^ 2)⁻¹ := by
  simpa only [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs] using
    Real.summable_abs_int_rpow (show (1 : ℝ) < 2 by norm_num)

theorem sparse_grid (W : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ‖(∑' n : ℤ, W (n / t)) - W 0‖ ≤ C * t ^ 2 := by
  let S := SchwartzMap.seminorm ℝ 2 0 W
  have hS : 0 ≤ S := apply_nonneg _ _
  let f (n : ℤ) := ((n : ℝ) ^ 2)⁻¹
  have hf : Summable f := summable_reciprocal_sq
  refine ⟨S * ∑' n, f n, mul_nonneg hS (tsum_nonneg fun n => by unfold f; positivity), ?_⟩
  intro t ht
  let g (n : ℤ) := if n = 0 then (0 : ℂ) else W (n / t)
  have he (n : ℤ) : ‖g n‖ ≤ S * t ^ 2 * f n := by
    by_cases hn : n = 0
    · simp [hn, g, f]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have h := W.norm_pow_mul_le_seminorm ℝ 2 (n / t)
    rw [Real.norm_eq_abs, sq_abs, div_pow] at h
    rw [show g n = W (n / t) by simp [g,hn], show f n = _ from rfl, ← div_eq_mul_inv]
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm ((n : ℝ) ^ 2)] at h
    exact h
  have hg := hf.mul_left (S * t ^ 2)
  have hg' : Summable g := Summable.of_norm_bounded hg he
  rw [(summable_scaled W ht.ne').tsum_eq_add_tsum_ite 0, Int.cast_zero, zero_div,
    add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hg'.norm).trans ((hg'.norm.tsum_le_tsum he hg).trans_eq ?_)
  rw [tsum_mul_left, mul_right_comm]

theorem fourier_at_zero (W : 𝓢(ℝ, ℂ)) : 𝓕 W 0 = ∫ x, W x := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  simp

/-- Uniform error in Poisson sampling, for both dense and sparse grids. -/
theorem sampling (W : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t →
      ‖(∑' n : ℤ, W (n * t)) - ((t⁻¹ : ℝ) : ℂ) * ∫ x, W x‖ ≤ C := by
  obtain ⟨A,hA,h₁⟩ := sparse_grid W
  obtain ⟨B,hB,h₂⟩ := sparse_grid (𝓕 W)
  refine ⟨max B (A + ‖W 0‖ + ‖𝓕 W 0‖), le_max_of_le_left hB, fun t ht => ?_⟩
  rw [← fourier_at_zero]
  have hi : 0 < t⁻¹ := inv_pos.mpr ht
  have hn : ‖((t⁻¹ : ℝ) : ℂ)‖ = t⁻¹ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hi]
  rcases le_total t 1 with h | h
  · apply le_max_of_le_left
    have hp := poisson W ht 0
    simp only [zero_add, mul_zero, phase_zero, mul_one, tsum_mul_left,
      mul_comm t (_ : ℝ)] at hp
    rw [hp, ← mul_sub, norm_mul, hn]
    refine (mul_le_mul_of_nonneg_left (h₂ t ht) hi.le).trans ?_
    rw [show t⁻¹ * (B * t ^ 2) = B * t by field_simp]
    exact mul_le_of_le_one_right hB h
  · apply le_max_of_le_right
    have h' : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
    have he := h₁ t⁻¹ hi
    simp only [div_inv_eq_mul] at he
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_le_norm_sub_add _ _).trans (add_le_add_left
        (he.trans (mul_le_of_le_one_right hA (pow_le_one₀ hi.le h'))) _)
    · rw [norm_mul, hn]
      exact mul_le_of_le_one_left (norm_nonneg _) h'
end
end Smooth
end PrimeVariance
