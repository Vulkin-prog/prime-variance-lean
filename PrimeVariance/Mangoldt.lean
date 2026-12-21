module

public import PrimeVariance.Subpower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weight of prime powers excluded by a coprimality condition -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


variable {X : ℝ} {c n : ℕ}

theorem primePower_dvd (hX : 1 ≤ X) (hn : (n : ℝ) ≤ X)
    (hc : ¬ n.Coprime c) (h : Λ n ≠ 0) :
    n ∣ c ^ ⌊Real.log X / Real.log 2⌋₊ := by
  obtain ⟨p,k,hp,_,rfl⟩ :=
    (isPrimePow_nat_iff n).mp (not_not.mp (mt vonMangoldt_eq_zero_iff.mpr h))
  have hd : p ∣ c := hp.dvd_iff_not_coprime.mpr fun h => hc (h.pow_left k)
  refine (pow_dvd_pow_of_dvd hd k).trans (pow_dvd_pow c ?_)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Nat.cast_pow] at hn
  rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg hX) h₂.le), le_div_iff₀ h₂]
  calc
    _ ≤ (k : ℝ) * Real.log p := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) hp') (by positivity)
    _ = _ := (Real.log_pow _ _).symm
    _ ≤ _ := Real.log_le_log (pow_pos (lt_of_lt_of_le (by norm_num) hp') _) hn

/-- All the nonzero terms divide a single power of c. -/
theorem excluded_mass {s : Finset ℕ} (hX : 1 ≤ X) (hs : ∀ n ∈ s, (n : ℝ) ≤ X)
    (hc : 0 < c) :
    ∑ n ∈ s with ¬ n.Coprime c, Λ n ≤ Real.log X / Real.log 2 * Real.log c := by
  let k := ⌊Real.log X / Real.log 2⌋₊
  let t := s.filter (fun n => ¬ n.Coprime c)
  have he : ∑ n ∈ t, Λ n = ∑ n ∈ t with Λ n ≠ 0, Λ n :=
    (sum_subset (filter_subset _ _) fun n hn h => by
      exact not_not.mp fun h₀ => h (mem_filter.mpr ⟨hn,h₀⟩)).symm
  have ht : t.filter (fun n => Λ n ≠ 0) ⊆ (c ^ k).divisors := by
    intro n hn
    obtain ⟨hn,h₀⟩ := mem_filter.mp hn
    obtain ⟨hs',hnc⟩ := mem_filter.mp hn
    exact Nat.mem_divisors.mpr ⟨primePower_dvd hX (hs n hs') hnc h₀, pow_ne_zero _ hc.ne'⟩
  apply he.le.trans
  apply (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => vonMangoldt_nonneg)).trans
  rw [vonMangoldt_sum, Nat.cast_pow, Real.log_pow]
  exact mul_le_mul_of_nonneg_right
    (Nat.floor_le (div_nonneg (Real.log_nonneg hX) (Real.log_nonneg (by norm_num))))
    (Real.log_nonneg (by exact_mod_cast hc))

/-- Uniform replacement rule for a pair of summands agreeing on the units. -/
theorem excluded_error {s : Finset ℕ} (hX : 1 ≤ X) (hs : ∀ n ∈ s, (n : ℝ) ≤ X)
    (hc : 0 < c) {f g : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ n ∈ s, n.Coprime c → f n = g n)
    (h : ∀ n ∈ s, ¬ n.Coprime c → ‖f n - g n‖ ≤ Λ n * B) :
    ‖(∑ n ∈ s, f n) - ∑ n ∈ s, g n‖ ≤ Real.log X / Real.log 2 * Real.log c * B := by
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (excluded_mass hX hs hc) hB)
  rw [sum_mul, sum_filter]
  refine sum_le_sum fun n hn => ?_
  split
  next h' => exact h n hn h'
  next h' => simp [he n hn (not_not.mp h')]

theorem excluded_range {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ {c : ℕ}, 0 < c → (c : ℝ) ≤ X ^ 2 →
      Real.log X / Real.log 2 * Real.log c ≤ X ^ δ := by
  have hd : 0 < δ / 3 := by positivity
  have ht := tendsto_rpow_atTop hd
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (eventually_ge_atTop (2 / Real.log 2)),
    (isLittleO_log_rpow_atTop hd).eventuallyLE] with X hX he h c hc hcX
  have h₀ := zero_lt_one.trans_le hX
  have h₂ := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hlog := Real.log_nonneg hX
  have hc' : 1 ≤ (c : ℝ) := by exact_mod_cast hc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog,
    abs_of_nonneg (by positivity)] at h
  have hl := Real.log_le_log (zero_lt_one.trans_le hc') hcX
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  calc
    _ ≤ Real.log X / Real.log 2 * (2 * Real.log X) := by gcongr
    _ = 2 / Real.log 2 * (Real.log X) ^ 2 := by ring
    _ ≤ X ^ (δ/3) * (X ^ (δ/3)) ^ 2 :=
      mul_le_mul he (pow_le_pow_left₀ hlog h _) (sq_nonneg _) (by positivity)
    _ = _ := by
      rw [← pow_succ', ← Real.rpow_mul_natCast h₀.le]
      congr 1
      norm_num

end
end PrimeVariance
