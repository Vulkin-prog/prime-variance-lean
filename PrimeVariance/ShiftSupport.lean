module

public import PrimeVariance.Translation
public import PrimeVariance.ScaledGrid
public import PrimeVariance.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Three windows for the translated test -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
namespace Smooth
@[expose] public section

variable {Φ : 𝓢(ℝ, ℂ)} {T : ℝ} {σ : Sign}

theorem shift_vanish (hΦ : Mixed.Cutoff Φ 1) (hT : 0 ≤ T) :
    ∀ x ≤ 0, shift Φ T x = 0 := by
  intro x hx
  by_contra he
  exact (not_lt.mpr (sub_nonpos.mpr (hx.trans hT))) (hΦ _ he).1

theorem energy_shift_G (hΦ : Mixed.Cutoff Φ 1) (hT : 0 ≤ T) (σ : Sign) :
    energy (G σ (shift Φ T)) = 2*energy Φ := by
  rw [energy_G _ _ (shift_vanish hΦ hT), energy_shift]

theorem parity_near (hΦ : Mixed.Cutoff Φ 1) {x : ℝ} (h : parityPart σ (shift Φ T) x ≠ 0) :
    |x - T| ≤ 1 ∨ |x + T| ≤ 1 := by
  by_cases hx : Φ (x-T) = 0
  · have hh : Φ (-x-T) ≠ 0 := fun hh => h (by simp [hx,hh])
    obtain ⟨hl,hu⟩ := hΦ _ hh
    exact .inr (abs_le.mpr ⟨by linarith, by linarith⟩)
  · obtain ⟨hl,hu⟩ := hΦ _ hx
    exact .inl (abs_le.mpr ⟨by linarith,hu⟩)

/-- The Fourier transform of the whole square, with both signs included. -/
theorem three_windows (hΦ : Mixed.Cutoff Φ 1) {v : ℝ}
    (hv : 𝓕 (square (G σ (shift Φ T))) v ≠ 0) :
    |v| ≤ 2 ∨ |v - 2*T| ≤ 2 ∨ |v + 2*T| ≤ 2 := by
  rw [← fourier_parity,autocorrelation] at hv
  by_contra hh
  apply hv
  apply integral_eq_zero_of_ae
  filter_upwards with x
  rw [shift_apply]
  by_cases h : parityPart σ (shift Φ T) x = 0
  · simp [h]
  by_cases h' : parityPart σ (shift Φ T) (x-v) = 0
  · simp [h']
  exfalso
  apply hh
  rcases parity_near hΦ h with h₁ | h₁ <;> rcases parity_near hΦ h' with h₂ | h₂ <;>
    rw [abs_le] at h₁ h₂
  · exact .inl (abs_le.mpr ⟨by linarith,by linarith⟩)
  · exact .inr (.inl (abs_le.mpr ⟨by linarith,by linarith⟩))
  · exact .inr (.inr (abs_le.mpr ⟨by linarith,by linarith⟩))
  · exact .inl (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem step_energy (W : 𝓢(ℝ, ℂ)) {u : ℝ} (hu : 0 < u) :
    Summable fun n : ℤ => ‖W (n*u)‖^2 := by
  rw [← Complex.summable_ofReal]
  simp only [← square_apply]
  exact summable_step _ hu

theorem norm_step_square (W : 𝓢(ℝ, ℂ)) (u : ℝ) :
    ‖∑' n : ℤ, square W (n*u)‖ = ∑' n : ℤ, ‖W (n*u)‖^2 := by
  simp only [square_apply, ← Complex.ofReal_tsum, Complex.norm_real,Real.norm_eq_abs]
  exact abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _)

theorem coarse_sampling (W : 𝓢(ℝ, ℂ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, 0 < u →
      ∑' n : ℤ, ‖W (n*u)‖^2 ≤ B + u⁻¹*energy W := by
  obtain ⟨B,hB,h⟩ := sampling (square W)
  refine ⟨B,hB,fun u hu => ?_⟩
  rw [← norm_step_square]
  apply (norm_le_norm_sub_add _ _).trans (add_le_add (h u hu) ?_)
  rw [integral_square, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by positivity) (energy_nonneg _))]

/-- At coarse spacings a phase-free majorant suffices. -/
theorem shifted_sparse (Φ : 𝓢(ℝ, ℂ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (T : ℝ) (σ : Sign) (u : ℝ), 0 < u →
      ‖(∑' n : ℤ, square (G σ (shift Φ T)) (n*u)) -
        ((u⁻¹ : ℝ) : ℂ) * ∫ v, square (G σ (shift Φ T)) v‖ ≤ B * (1 + u⁻¹) := by
  let W := 𝓕 Φ
  obtain ⟨B,hB,h⟩ := coarse_sampling W
  let B' := 4*B + 8*energy Φ
  have he := energy_nonneg Φ
  refine ⟨B',by unfold B'; positivity,fun T σ u hu => ?_⟩
  have hE : energy W = energy Φ := SchwartzMap.integral_norm_sq_fourier Φ
  have ht : (∑' n : ℤ, ‖W (-(n*u))‖^2) = ∑' n : ℤ, ‖W (n*u)‖^2 := by
    simpa only [show ∀ x : ℤ, Equiv.neg ℤ x = -x from fun _ => rfl, Int.cast_neg,neg_mul] using (Equiv.neg ℤ).tsum_eq (fun n : ℤ => ‖W (n*u)‖^2)
  have hc : Summable fun n : ℤ => ‖W (-(n*u))‖^2 := by
    simpa only [Function.comp_def,Int.cast_neg,neg_mul] using
      (step_energy W hu).comp_injective (neg_injective (G := ℤ))
  have hs : (∑' n : ℤ, ‖G σ (shift Φ T) (n*u)‖^2) ≤ 4 * (B + u⁻¹ * energy Φ) := by
    apply ((step_energy (G σ (shift Φ T)) hu).tsum_le_tsum (fun n : ℤ => show ‖G σ (shift Φ T) (n*u)‖^2 ≤
      2*(‖W (n*u)‖^2 + ‖W (-(n*u))‖^2) from ?_) (((step_energy W hu).add hc).mul_left 2)).trans
    · rw [tsum_mul_left, (step_energy W hu).tsum_add hc, ht, ← hE]
      linarith only [h u hu]
    · refine (pow_le_pow_left₀ (norm_nonneg _) (G_shift_bound _ _ _ _) 2).trans ?_
      unfold W
      nlinarith [sq_nonneg (‖𝓕 Φ (n*u)‖ - ‖𝓕 Φ (-(n*u))‖)]
  have he' : energy (G σ (shift Φ T)) ≤ 4 * energy Φ := by
    rw [← fourier_parity, energy, SchwartzMap.integral_norm_sq_fourier, ← energy_shift Φ T,
      energy]
    let F := shift Φ T
    have hr : ∫ x : ℝ, ‖F (-x)‖^2 = ∫ x, ‖F x‖^2 := integral_neg_eq_self (fun x => ‖F x‖^2) volume
    apply (integral_mono (integrable_sq _) (((integrable_sq F).add
      (integrable_sq (reflect F))).const_mul 2) (fun x => ?_)).trans
    · simp only [Pi.add_apply]; rw [integral_const_mul, integral_add (integrable_sq F) (integrable_sq (reflect F))]
      simp only [reflect_apply,hr]
      unfold F
      linarith
    · dsimp only [Pi.add_apply,parityPart_apply, reflect_apply]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      rw [norm_mul, Sign.norm,one_mul]
      change (‖F x‖+‖F (-x)‖)^2 ≤ 2*_
      nlinarith [sq_nonneg (‖F x‖ - ‖F (-x)‖)]
  apply (norm_sub_le _ _).trans
  rw [norm_step_square,integral_square, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (energy_nonneg _))]
  unfold B'
  nlinarith [mul_le_mul_of_nonneg_left he' (inv_pos.mpr hu).le,
    mul_nonneg hB (inv_pos.mpr hu).le,mul_nonneg he (inv_pos.mpr hu).le]

end
end Smooth
end PrimeVariance
