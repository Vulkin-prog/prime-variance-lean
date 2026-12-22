module

public import ProofNotes.PairSieve
public import PrimeVariance.PrimeDivisors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Logarithmic truncation of the positive sieve weights -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Pairs
@[expose] public section

variable {s t u : Finset ℕ} {n i j m p a b h : ℕ} {X Y Z : ℝ}

def full (h : ℕ) (u : Finset ℕ) := ∑ s ∈ u.powerset, signal h s

theorem full_prod (h : ℕ) (u : Finset ℕ) : full h u = ∏ p ∈ u, (1+gain h p) :=
  (prod_one_add u).symm

theorem full_pos (h : ℕ) (hu : primeSet u) : 0 < full h u := by
  rw [full_prod]
  exact prod_pos fun p hp => add_pos zero_lt_one (gain_pos h (hu p hp))

/-- The probability that p occurs in the subset is exactly κ(p)/p. -/
theorem frequency (h : ℕ) (hu : primeSet u) (hp : p ∈ u) :
    (∑ s ∈ u.powerset with p ∈ s, signal h s) = kappa h p / p * full h u := by
  let A := u.powerset.filter (fun s => p ∈ s)
  let B := u.powerset.filter (fun s => p ∉ s)
  have he : (∑ s ∈ A, signal h s) = gain h p * ∑ s ∈ B, signal h s := by
    symm
    rw [mul_sum]
    refine sum_nbij' (insert p) (fun s => s.erase p) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hl,hn⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp (mem_powerset.mp hl)),
        mem_insert_self _ _⟩
    · intro s hs
      obtain ⟨hl,_⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hl)),
        notMem_erase _ _⟩
    · exact fun _ hs => erase_insert (mem_filter.mp hs).2
    · exact fun _ hs => insert_erase (mem_filter.mp hs).2
    · exact fun _ hs => (prod_insert (mem_filter.mp hs).2).symm
  have ha : full h u = (1+gain h p)*(∑ s ∈ B, signal h s) := by
    have hh : (∑ s ∈ A, signal h s) + (∑ s ∈ B, signal h s) = full h u :=
      sum_filter_add_sum_filter_not u.powerset (fun s => p ∈ s) (signal h)
    rw [← hh,he]
    ring
  have hj : kappa h p / (p:ℝ) * (1+gain h p) = gain h p := by
    rw [div_mul_eq_mul_div,div_eq_iff (by exact_mod_cast (hu p hp).ne_zero),
      mul_comm (kappa h p),gain_balance h (hu p hp),mul_comm]
  rw [ha,← mul_assoc,hj]
  exact he

theorem log_modulus (hu : primeSet u) (hs : s ∈ u.powerset) :
    Real.log (modulus s) = ∑ p ∈ u, if p ∈ s then Real.log p else 0 := by
  have hl := mem_powerset.mp hs
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hl,← Real.log_prod,← Nat.cast_prod]
  · rfl
  · exact fun p hp => Nat.cast_ne_zero.mpr (hu p (hl hp)).ne_zero

theorem log_identity (h : ℕ) (hu : primeSet u) :
    (∑ s ∈ u.powerset, signal h s * Real.log (modulus s)) =
      (∑ p ∈ u, kappa h p * (Real.log p / p)) * full h u := by
  have hl (s : Finset ℕ) (hs : s ∈ u.powerset) :
      signal h s * Real.log (modulus s) =
        ∑ p ∈ u, if p ∈ s then signal h s * Real.log p else 0 := by
    simp only [log_modulus hu hs,mul_sum,mul_ite,mul_zero]
  rw [sum_congr rfl hl,sum_comm,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter,← sum_mul,frequency h hu hp]
  ring

/-- The sieving primes up to Y. -/
def base (Y : ℝ) := Nat.primesLE ⌊Y⌋₊

theorem base_prime (Y : ℝ) : primeSet (base Y) :=
  fun _ hp => Nat.prime_of_mem_primesLE hp

theorem base_bound (hy : 0 ≤ Y) : ∀ p ∈ base Y, (p:ℝ) ≤ Y :=
  fun _ hp => (Nat.le_floor_iff hy).mp (Nat.mem_primesLE.mp hp).1

theorem log_base (hy : 1 ≤ Y) :
    (∑ p ∈ base Y, Real.log p / p) ≤ 4 + Real.log Y := by
  let u := base Y
  let n := ⌈3*Y⌉₊
  have hh : 3*Y ≤ (n:ℝ) := Nat.le_ceil _
  have hn : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
  have hc : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have he : Real.log (modulus u) ≤ n := by
    change Real.log (primorial ⌊Y⌋₊) ≤ _
    rw [← Chebyshev.theta_eq_log_primorial]
    exact (Chebyshev.theta_le_log4_mul_x (zero_le_one.trans hy)).trans
      ((mul_le_mul_of_nonneg_right hc (zero_le_one.trans hy)).trans hh)
  have hm := Gaussian.log_prime_sum (S := u.subtype Nat.Prime) (modulus_pos (base_prime Y))
    (fun p hp => dvd_prod_of_mem _ (mem_subtype.mp hp)) hn he
  have hi := sum_subtype_eq_sum_filter (s := u) (p := Nat.Prime) (fun p : ℕ => Real.log p / p)
  rw [filter_true_of_mem (base_prime Y)] at hi
  have hk : (n:ℝ) ≤ 4 * Y := by
    have hu : (n:ℝ) < 3*Y+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hv := Real.log_le_log (by positivity) hk
  rw [Real.log_mul (by norm_num) (by linarith)] at hv
  exact hi.ge.trans (hm.trans (by linarith))

theorem log_budget (h : ℕ) (hy : 1 ≤ Y) (hl : 4 ≤ Real.log Y) :
    (∑ s ∈ (base Y).powerset, signal h s * Real.log (modulus s)) ≤
      (4 * Real.log Y) * full h (base Y) := by
  rw [log_identity h (base_prime Y)]
  refine mul_le_mul_of_nonneg_right ?_ (full_pos h (base_prime Y)).le
  calc
    _ ≤ ∑ p ∈ base Y, 2 * (Real.log p / p) := by
      refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
        (kappa_bounds h (base_prime Y p hp)).2.1 ?_
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast (base_prime Y p hp).one_le))
        (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [log_base hy]

/-- At least half the mass has modulus at most Y^8. -/
theorem half_mass (h : ℕ) (hy : 1 ≤ Y) (hl : 4 ≤ Real.log Y) :
    full h (base Y) ≤ 2 * mass h (base Y) (Y^8) := by
  have hn := zero_lt_one.trans_le hy
  have he : 8 * Real.log Y * full h (base Y) ≤
      (∑ s ∈ (base Y).powerset, signal h s * Real.log (modulus s)) +
      8 * Real.log Y * mass h (base Y) (Y^8) := by
    rw [full,mass,cutoff,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    have hp := subprimes (base_prime Y) (mem_powerset.mp hs)
    have h₀ := signal_pos h hp
    have hm : (1:ℝ) ≤ modulus s := by exact_mod_cast modulus_pos hp
    split_ifs with hc
    · exact le_add_of_nonneg_left (mul_nonneg h₀.le (Real.log_nonneg hm))
    · have hw := Real.log_le_log (by positivity) (le_of_not_ge hc)
      rw [Real.log_pow,Nat.cast_ofNat] at hw
      rw [mul_zero,add_zero,mul_comm (signal h s)]
      exact mul_le_mul_of_nonneg_right hw h₀.le
  apply le_of_mul_le_mul_left _ (show 0 < Real.log Y by linarith)
  linarith [log_budget h hy hl]

end
end PrimeVariance.Pairs
