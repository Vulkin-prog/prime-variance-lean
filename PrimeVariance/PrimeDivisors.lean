module

public import PrimeVariance.EulerGood
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two elementary bounds for the primes dividing a modulus -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}
variable {σ τ : Equiv.Perm (Fin k)}
variable {ι : Type*} {δ : ℝ} {a₁ a₂ b₁ b₂ z t : ℂ}
variable {m : ℕ} [NeZero m] {V : Box k} {i j : Fin k}
variable {S : Finset Nat.Primes} {α ε : ℝ}

theorem factorial_aux (n : ℕ) {p : ℕ} (hp : p.Prime) :
    p^(n/p) ∣ n.factorial := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n),
    Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
  simpa only [pow_one] using single_le_sum (f := fun i => n / p ^ i)
    (fun _ _ => Nat.zero_le _) (mem_Ico.mpr
      (show 1 ≤ 1 ∧ 1 < Nat.log p n + 2 by omega))

theorem prime_product_divides (hd : ∀ p ∈ S, (p:ℕ) ∣ q) (n : ℕ) :
    (∏ p ∈ S, (p:ℕ)^(n/(p:ℕ)+1)) ∣ n.factorial * q := by
  refine prod_dvd_of_isRelPrime (fun p _ t _ h => ?_) fun p hp => ?_
  · exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes p.2 t.2).mpr
      (fun e => h (Subtype.ext e))).pow _ _)
  · rw [pow_succ]
    exact mul_dvd_mul (factorial_aux n p.2) (hd p hp)

theorem log_prime_sum (hq : 0 < q) (hd : ∀ p ∈ S, (p:ℕ) ∣ q)
    (hn : 0 < n) (hl : Real.log q ≤ n) :
    ∑ p ∈ S, Real.log (p:ℕ)/(p:ℕ) ≤ 1 + Real.log n := by
  have hp (p : Nat.Primes) : 0 < ((p:ℕ):ℝ) := by exact_mod_cast p.2.pos
  have hh : (∏ p ∈ S, ((p:ℕ):ℝ)^(n/(p:ℕ)+1)) ≤ (n:ℝ)^n * q := by
    exact_mod_cast (Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos n) hq)
      (prime_product_divides hd n)).trans (Nat.mul_le_mul_right q (Nat.factorial_le_pow n))
  have ha := Real.log_le_log (prod_pos (fun p _ => pow_pos (hp p) _)) hh
  rw [Real.log_prod (fun p _ => (pow_pos (hp p) _).ne'),Real.log_mul (by positivity)
    (by positivity),Real.log_pow] at ha
  simp only [Real.log_pow] at ha
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
  rw [mul_sum]
  have hw (p : Nat.Primes) :
      (n:ℝ) * (Real.log (p:ℕ)/(p:ℕ)) ≤
        ((n/(p:ℕ)+1:ℕ):ℝ) * Real.log (p:ℕ) := by
    rw [← mul_div_assoc, mul_div_right_comm]
    have he := Nat.lt_mul_div_succ n p.2.pos
    have hc : (n:ℝ) / (p:ℕ) ≤ ((n/(p:ℕ)+1:ℕ):ℝ) := by
      rw [div_le_iff₀ (hp p),mul_comm]
      exact_mod_cast he.le
    exact mul_le_mul_of_nonneg_right hc (Real.log_nonneg (by exact_mod_cast p.2.one_lt.le))
  apply (sum_le_sum (fun p _ => hw p)).trans
  linarith

theorem log_prime_sum_bound (hq : 0 < q) (hd : ∀ p ∈ S, (p:ℕ) ∣ q)
    (hqX : (q:ℝ) ≤ X) (hX : 1 ≤ Real.log X) (hα : 0 < α)
    (hH : (Real.log X)^α ≤ H) :
    ∑ p ∈ S, Real.log (p:ℕ)/(p:ℕ) ≤ 2 + Real.log H / α := by
  have hx := zero_lt_one.trans_le hX
  have hn := (Nat.le_ceil (Real.log X))
  have hn' : 0 < ⌈Real.log X⌉₊ := by exact_mod_cast hx.trans_le hn
  apply (log_prime_sum hq hd hn' ((Real.log_le_log (by positivity) hqX).trans hn)).trans
  have he := Real.log_le_log (by positivity : (0:ℝ) < ⌈Real.log X⌉₊)
    (show (⌈Real.log X⌉₊:ℝ) ≤ 2 * Real.log X by linarith [Nat.ceil_lt_add_one hx.le])
  rw [Real.log_mul (by norm_num) hx.ne'] at he
  have hw := Real.log_le_log (by positivity) hH
  rw [Real.log_rpow hx] at hw
  have hc : Real.log (Real.log X) ≤ Real.log H / α := by
    rw [le_div_iff₀ hα,mul_comm]; exact hw
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]



def tiny (ε : ℝ) : ℝ := ⌈Real.exp ε⁻¹⌉₊

theorem tiny_nonneg (ε : ℝ) : 0 ≤ tiny ε := by unfold tiny; positivity

theorem small_prime_count (ε : ℝ) (S : Finset Nat.Primes) :
    (∑ p ∈ S, if Real.log (p:ℕ) < ε⁻¹ then (1:ℝ) else 0) ≤ tiny ε := by
  rw [sum_boole,tiny]
  norm_cast
  let T := range ⌈Real.exp ε⁻¹⌉₊
  have he : T.card = ⌈Real.exp ε⁻¹⌉₊ := card_range _
  rw [← he]
  refine card_le_card_of_injOn Subtype.val ?_ (Nat.Primes.coe_nat_injective.injOn)
  intro p hp
  exact mem_range.mpr (Nat.lt_ceil.mpr ((Real.log_lt_iff_lt_exp
    (by exact_mod_cast p.2.pos : (0:ℝ) < (p:ℕ))).mp (mem_filter.mp hp).2))

theorem prime_reciprocal (hε : 0 < ε) (S : Finset Nat.Primes) :
    ∑ p ∈ S, 1 / ((p:ℕ):ℝ) ≤ tiny ε + ε * ∑ p ∈ S, Real.log (p:ℕ)/(p:ℕ) := by
  apply le_trans _ (add_le_add_left (small_prime_count ε S) _)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum (fun p _ => ?_)
  have hp : (1:ℝ) ≤ (p:ℕ) := by exact_mod_cast p.2.one_lt.le
  have hh := Real.log_nonneg hp
  split_ifs with h
  · exact (div_le_self (by norm_num) hp).trans (le_add_of_nonneg_right (by positivity))
  · rw [zero_add,← mul_div_assoc]
    have he := mul_le_mul_of_nonneg_left (le_of_not_gt h) hε.le
    rw [mul_inv_cancel₀ hε.ne'] at he
    exact div_le_div_of_nonneg_right he (by positivity)

structure DivisorRange (q : ℕ) (X H α : ℝ) : Prop where
  pos : 0 < q
  upper : (q:ℝ) ≤ X
  large : 1 ≤ Real.log X
  exponent : 0 < α
  width : (Real.log X)^α ≤ H

theorem DivisorRange.one (h : DivisorRange q X H α) : 1 ≤ H :=
  (Real.one_le_rpow h.large h.exponent.le).trans h.width

theorem DivisorRange.height (h : DivisorRange q X H α) : 0 < H := zero_lt_one.trans_le h.one

theorem DivisorRange.log_sum (h : DivisorRange q X H α) (hd : ∀ p ∈ S, (p:ℕ) ∣ q) :
    ∑ p ∈ S, Real.log (p:ℕ)/(p:ℕ) ≤ 2 + Real.log H / α :=
  log_prime_sum_bound h.pos hd h.upper h.large h.exponent h.width

theorem DivisorRange.reciprocal (h : DivisorRange q X H α) (hd : ∀ p ∈ S, (p:ℕ) ∣ q)
    (hε : 0 < ε) :
    ∑ p ∈ S, 1 / ((p:ℕ):ℝ) ≤ tiny ε + ε * (2 + Real.log H / α) :=
  (prime_reciprocal hε S).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (h.log_sum hd) hε.le) _)

end Gaussian

end
end PrimeVariance
