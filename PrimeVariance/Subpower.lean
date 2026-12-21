module

public import PrimeVariance.Band
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform subpower bounds for the arithmetic weights -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section

/-- A common power loss for all integers up to the square of a scale. -/
theorem divisor_range {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ {n : ℕ}, 0 < n → (n : ℝ) ≤ X ^ 2 →
      (n.divisors.card : ℝ) ≤ X ^ δ := by
  obtain ⟨B,hB,h⟩ := divisor_bound (show 0 < δ / 4 by positivity)
  have ht := tendsto_rpow_atTop (show 0 < δ / 2 by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop B), eventually_gt_atTop 0]
    with X hBX hX n hn hnX
  calc
    _ ≤ B * (n : ℝ) ^ (δ/4) := h _ hn.ne'
    _ ≤ X ^ (δ/2) * (X ^ 2) ^ (δ/4) :=
      mul_le_mul hBX (Real.rpow_le_rpow (by positivity) hnX (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul hX.le, ← Real.rpow_add hX]
      norm_num
      ring_nf

theorem harmonic_range {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ s : Finset ℕ, (∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ X) →
      ∑ n ∈ s, 1 / (n : ℝ) ≤ X ^ δ := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop 2),
    (isLittleO_log_rpow_atTop hδ).def (show (0 : ℝ) < 1 / 2 by norm_num)]
    with X hX h₂ h s hs
  have hX' := zero_le_one.trans hX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hX),
    abs_of_nonneg (Real.rpow_nonneg hX' _)] at h
  have hsub : s ⊆ Icc 1 ⌊X⌋₊ := fun n hn =>
    mem_Icc.mpr ⟨(hs n hn).1, (Nat.le_floor_iff hX').mpr (hs n hn).2⟩
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
  have hh := harmonic_floor_le_one_add_log X hX
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hh
  simp only [one_div]
  exact hh.trans (by linarith)

theorem totient_ratio {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / n.totient ≤ n.divisors.card := by
  have ht := Nat.totient_pos.mpr hn
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast totient_divisor_lower hn

theorem bandMass_range {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ s : Finset ℕ, (∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ X) →
      bandMass s ≤ X ^ δ := by
  have hd : 0 < δ/2 := by positivity
  filter_upwards [eventually_ge_atTop 1, harmonic_range hd, divisor_range hd]
    with X hX hh ht s hs
  have hX' := zero_lt_one.trans_le hX
  calc
    _ ≤ ∑ n ∈ s, X ^ (δ/2) * (1 / (n : ℝ)) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn₀,hnX⟩ := hs n hn
      have he := (totient_ratio hn₀).trans (ht hn₀ (hnX.trans (le_self_pow₀ hX (by decide))))
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_div, mul_comm, ← div_eq_mul_inv]
      exact he
    _ ≤ X ^ (δ/2) * X ^ (δ/2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hh s hs) (by positivity)
    _ = _ := by rw [← Real.rpow_add hX', add_halves]

end
end PrimeVariance
