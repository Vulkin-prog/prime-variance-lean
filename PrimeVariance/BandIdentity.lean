module

public import PrimeVariance.Band
public import PrimeVariance.DivisorSums
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An elementary finite identity for the mass of a squarefree band -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace BandEstimate

variable {n d k p : ℕ}

/-- The square-divisor test on coprime arguments. -/
def sqTest (n : ℕ) : ArithmeticFunction ℝ where
  toFun k := if k^2 ∣ n then k else 0
  map_zero' := by simp

theorem sqTest_apply (n k : ℕ) : sqTest n k = if k^2 ∣ n then (k : ℝ) else 0 := rfl

theorem sqTest_mult (n : ℕ) : (sqTest n).IsMultiplicative := by
  refine ⟨by simp [sqTest_apply],?_⟩
  intro a b h
  have he : (a*b)^2 ∣ n ↔ a^2 ∣ n ∧ b^2 ∣ n := by
    rw [mul_pow]
    exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
      fun h' => (h.pow 2 2).mul_dvd_of_dvd_of_dvd h'.1 h'.2⟩
  by_cases ha : a^2 ∣ n <;> by_cases hb : b^2 ∣ n <;> simp [sqTest_apply,he,ha,hb]

def kernel (n : ℕ) : ArithmeticFunction ℝ :=
  ((moebius : ArithmeticFunction ℝ).pmul
    (prodPrimeFactors (fun p => 1 - sqTest n p))).pdiv (totient : ArithmeticFunction ℝ)

theorem kernel_mult (n : ℕ) : (kernel n).IsMultiplicative :=
  (isMultiplicative_moebius.intCast.pmul (IsMultiplicative.prodPrimeFactors _)).pdiv
    isMultiplicative_totient.natCast

theorem kernel_prime (hp : Nat.Prime p) (n : ℕ) :
    kernel n p = -(1 - sqTest n p) / ((p-1 : ℕ) : ℝ) := by
  simp only [kernel,pdiv_apply,pmul_apply,intCoe_apply,natCoe_apply,totient_apply,
    moebius_apply_prime hp,Int.cast_neg,Int.cast_one,neg_one_mul,Nat.totient_prime hp,
    prodPrimeFactors_apply hp.ne_zero,hp.primeFactors,prod_singleton]

theorem cancel (hn : n ≠ 0) (h : ¬ Squarefree n) :
    ∏ p ∈ n.primeFactors, (1 - kernel n p) = 0 := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨p,hp,hd⟩ := h
  apply prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_right _ _).trans hd,hn⟩)
  have he : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [kernel_prime hp, sqTest_apply, sq, ite_eq_left hd,
    Nat.cast_sub hp.one_lt.le,Nat.cast_one,neg_sub,div_self (by linarith),sub_self]

theorem inner (hd : d ≠ 0) (n : ℕ) :
    (moebius d : ℝ) * kernel n d =
      if Squarefree d then (1 / (d.totient : ℝ)) *
        ∑ k ∈ d.divisors, (moebius k : ℝ) * sqTest n k else 0 := by
  have he := (sqTest_mult n).prodPrimeFactors_one_sub (sqTest n) hd
  simp only [kernel,pdiv_apply,pmul_apply,natCoe_apply,intCoe_apply,totient_apply,
    prodPrimeFactors_apply hd, he]
  by_cases hs : Squarefree d
  · rw [ite_eq_left hs, ← mul_div_assoc, ← mul_assoc, ← sq, ← Int.cast_pow,
      moebius_sq_eq_one_of_squarefree hs, Int.cast_one]
    ring
  · simp [hs,moebius_eq_zero_of_not_squarefree hs]

theorem sqfree_inner (hn : Squarefree n) (hd : d ∣ n) :
    ∑ k ∈ d.divisors, (moebius k : ℝ) * sqTest n k = 1 := by
  rw [sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd _,
    (hn.squarefree_of_dvd hd).ne_zero⟩)]
  · simp [sqTest_apply]
  · intro k _ hk
    have hu : ¬ k^2 ∣ n := fun h => hk (Nat.isUnit_iff.mp (hn k (by rwa [← sq])))
    simp [sqTest_apply,hu]


theorem evaluated (hn : 0 < n) :
    ∑ d ∈ locals n, (1 / (d.totient : ℝ)) *
      ∑ k ∈ d.divisors, (moebius k : ℝ) * sqTest n k =
      if Squarefree n then n / (n.totient : ℝ) else 0 := by
  by_cases hs : Squarefree n
  · have : NeZero n := ⟨hn.ne'⟩
    rw [ite_eq_left hs, ← local_mass]
    exact sum_congr rfl fun d hd => by rw [sqfree_inner hs (mem_locals.mp hd).1,mul_one]
  rw [ite_eq_right hs,← cancel hn.ne' hs,
    (kernel_mult n).prodPrimeFactors_one_sub (kernel n) hn.ne',locals,sum_filter]
  exact sum_congr rfl fun d hd => (inner (Nat.pos_of_mem_divisors hd).ne' n).symm

theorem flag (hd : Squarefree d) (hk : k ∣ d) (hn : d ∣ n) :
    k^2 ∣ n ↔ d*k ∣ n := by
  have he := Nat.mul_div_cancel' hk
  have hc : k.Coprime (d/k) :=
    Nat.coprime_of_squarefree_mul (show Squarefree (k*(d/k)) by rwa [he])
  constructor
  · intro h
    have hh := (hc.pow_left 2).mul_dvd_of_dvd_of_dvd h ((Nat.div_dvd_of_dvd hk).trans hn)
    rwa [show d*k = k^2*(d/k) from by calc
      d*k = (k*(d/k))*k := by rw [he]
      _ = _ := by ring]
  · exact fun h => (show k^2 ∣ d*k from by rw [sq]; exact mul_dvd_mul_right hk _).trans h

/-- Finite convolution identity. No estimates for Euler products are required. -/
theorem identity (hn : 0 < n) :
    (if Squarefree n then 1 / (n.totient : ℝ) else 0) =
      ∑ d ∈ locals n, ∑ k ∈ d.divisors,
        if d*k ∣ n then (moebius k : ℝ)*k / (d.totient*n : ℝ) else 0 := by
  have hn' : 0 < (n : ℝ) := by positivity
  calc
    _ = (if Squarefree n then n / (n.totient : ℝ) else 0) / n := by
      split
      · field_simp
      · exact (zero_div _).symm
    _ = _ := by
      rw [← evaluated hn, sum_div]
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨h,_,hs⟩ := mem_locals.mp hd
      rw [mul_sum,sum_div]
      refine sum_congr rfl fun k hk => ?_
      simp only [sqTest_apply, flag hs (Nat.dvd_of_mem_divisors hk) h]
      split
      · ring
      · simp
end BandEstimate

end
end PrimeVariance
