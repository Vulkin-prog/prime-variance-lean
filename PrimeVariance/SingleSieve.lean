module

public import PrimeVariance.Small
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An average over all primitive characters of the same modulus -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

/-- A set of shifts in one interval. The origin may be arbitrarily large. -/
structure Window (T : Finset ℤ) (M : ℝ) : Prop where
  one : 1 ≤ M
  card : (T.card : ℝ) ≤ M
  span : ∃ z : ℤ, ∀ k ∈ T, z ≤ k ∧ (k : ℝ) ≤ z + M

variable {T : Finset ℤ} {M C : ℝ}

theorem Window.sieve (h : Window T M) (q : ℕ) [NeZero q] (z : ℤ → ℂ) :
    ∑ χ ∈ primitive q, ‖∑ k ∈ T, z k * χ k‖ ^ 2 ≤
      (28 * M + 4 * q) * ∑ k ∈ T, ‖z k‖ ^ 2 := by
  obtain ⟨b,hb⟩ := h.span
  let d : Unit → ℕ := fun _ => q
  have hd : Farey.CommonBound d q := fun _ _ => ⟨q,NeZero.pos q,le_rfl,dvd_refl _,dvd_refl _⟩
  have hi : Function.Injective d := fun i j _ => Subsingleton.elim i j
  have h' := LargeSieve.sieve d hi hd (by positivity) h.one T b hb z
  rw [Fintype.sum_sigma] at h'
  simpa only [d, LargeSieve.kernel, Fintype.sum_unique, sum_coe_sort (primitive q)
    (fun χ => ‖∑ k ∈ T, z k * χ k‖ ^ 2)] using h'

theorem Window.mean_sq (h : Window T M) (q : ℕ) [NeZero q] {z : ℤ → ℂ}
    (hz : ∀ k ∈ T, ‖z k‖ ≤ C) :
    ∑ χ ∈ primitive q, ‖∑ k ∈ T, z k * conj (χ k)‖ ^ 2 ≤
      (28 * M + 4 * q) * (M * C ^ 2) := by
  have hm := zero_lt_one.trans_le h.one
  have he (χ : DC q) : ‖∑ k ∈ T, z k * conj (χ k)‖ =
      ‖∑ k ∈ T, conj (z k) * χ k‖ := by
    conv_lhs => rw [← Complex.norm_conj]
    rw [map_sum]
    simp only [map_mul, Complex.conj_conj]
  simp_rw [he]
  apply (h.sieve q (fun k => conj (z k))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Complex.norm_conj]
  exact ((sum_le_sum (fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hz k hk) 2)).trans_eq
    (by rw [sum_const,nsmul_eq_mul] : (∑ _k ∈ T, C ^ 2) = T.card * C ^ 2)).trans
      (mul_le_mul_of_nonneg_right h.card (sq_nonneg _))

/-- Arbitrary coefficients on the shift window, with a square root gain. -/
theorem Window.mean_abs (h : Window T M) (q : ℕ) [NeZero q] {z : ℤ → ℂ}
    (hC : 0 ≤ C) (hz : ∀ k ∈ T, ‖z k‖ ≤ C) :
    ∑ χ ∈ primitive q, ‖∑ k ∈ T, z k * conj (χ k)‖ ≤
      6 * C * (q * Real.sqrt M + Real.sqrt q * M) := by
  have hm := zero_lt_one.trans_le h.one
  have hcard : ((primitive q).card : ℝ) ≤ q :=
    Nat.cast_le.mpr ((card_le_totient _).trans (Nat.totient_le _))
  apply le_of_sq_le_sq _ (by positivity)
  have he := sum_mul_sq_le_sq_mul_sq (primitive q) (fun _ => (1 : ℝ))
    (fun χ => ‖∑ k ∈ T, z k * conj (χ k)‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at he
  apply (he.trans (mul_le_mul hcard (h.mean_sq q hz)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))).trans
  have hh (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      28 * y^2 + 4 * x^2 ≤ 6^2 * (x+y)^2 := by nlinarith
  have hi := mul_le_mul_of_nonneg_left
    (hh (q * Real.sqrt M) (Real.sqrt q * M) (by positivity) (by positivity)) (sq_nonneg C)
  rw [mul_pow (Real.sqrt q), Real.sq_sqrt (Nat.cast_nonneg q),
    mul_pow (q : ℝ), Real.sq_sqrt hm.le] at hi
  linarith only [hi]

end Mixed

end
end PrimeVariance
