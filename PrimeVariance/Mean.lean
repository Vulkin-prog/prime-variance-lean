module

public import PrimeVariance.FractionMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Means over a primitive parity family -/

open Finset Filter
open scoped ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section

variable {q : ℕ} {σ : Sign}

theorem mean_mono {f g : DC q → ℝ} (h : ∀ χ ∈ family q σ, f χ ≤ g χ) :
    mean q σ f ≤ mean q σ g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem mean_congr {f g : DC q → ℝ} (h : ∀ χ ∈ family q σ, f χ = g χ) :
    mean q σ f = mean q σ g := by rw [mean, mean, sum_congr rfl h]

theorem mean_mul (q : ℕ) (σ : Sign) (a : ℝ) (f : DC q → ℝ) :
    mean q σ (fun χ => a * f χ) = a * mean q σ f := by
  rw [mean, mean, ← mul_sum, mul_div_assoc]

theorem mean_add (q : ℕ) (σ : Sign) (f g : DC q → ℝ) :
    mean q σ (fun χ => f χ + g χ) = mean q σ f + mean q σ g := by
  rw [mean, mean, mean, sum_add_distrib, add_div]

theorem mean_const (hm : 0 < (family q σ).card) (c : ℝ) :
    mean q σ (fun _ => c) = c := by
  rw [mean, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity)]

theorem mean_sum {ι : Type*} (q : ℕ) (σ : Sign) (s : Finset ι) (f : DC q → ι → ℝ) :
    mean q σ (fun χ => ∑ i ∈ s, f χ i) = ∑ i ∈ s, mean q σ (fun χ => f χ i) := by
  simp only [mean]
  rw [sum_comm, sum_div]

theorem mean_nonneg {f : DC q → ℝ} (h : ∀ χ ∈ family q σ, 0 ≤ f χ) :
    0 ≤ mean q σ f := div_nonneg (sum_nonneg h) (by positivity)

/-- Keep a small relative error on the main term when adding a pointwise error. -/
theorem norm_sq_split (u v : ℂ) {D : ℝ} (hD : 0 < D) :
    ‖u‖ ^ 2 ≤ (1 + 1 / D) * ‖v‖ ^ 2 + (1 + D) * ‖u - v‖ ^ 2 := by
  have hn := norm_le_norm_sub_add u v
  refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
  apply le_of_mul_le_mul_left _ hD
  field_simp
  nlinarith [sq_nonneg (D * ‖u - v‖ - ‖v‖)]

theorem mean_sq_split (hm : 0 < (family q σ).card)
    (f g : DC q → ℂ) {Y D : ℝ} (hY : 0 ≤ Y) (hD : 0 < D)
    (h : ∀ χ ∈ family q σ, Y * ‖f χ - g χ‖ ^ 2 ≤ 1 / D ^ 2) :
    Y * mean q σ (fun χ => ‖f χ‖ ^ 2) ≤
      (1 + 1 / D) * (Y * mean q σ (fun χ => ‖g χ‖ ^ 2)) + (1 + D) * (1 / D ^ 2) := by
  rw [← mean_mul, ← mean_mul, ← mean_mul, ← mean_const hm ((1 + D) * (1 / D ^ 2)),
    ← mean_add]
  refine mean_mono fun χ hχ => ?_
  apply (mul_le_mul_of_nonneg_left (norm_sq_split (f χ) (g χ) hD) hY).trans
  rw [mul_add, mul_left_comm Y, mul_left_comm Y]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (h χ hχ) (by positivity)) _

end
end PrimeVariance
