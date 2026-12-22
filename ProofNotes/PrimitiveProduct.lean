module

public import ProofNotes.TotientConstant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An exact local product for the primitive count at every modulus -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Fractional
@[expose] public section

variable {q a b p : ℕ}

def singleFactor (q p : ℕ) : ℝ :=
  if p^2 ∣ q then 1 else 1 - 1/((p:ℝ)-1)^2

theorem single_left (hc : a.Coprime b) (hp : p ∈ a.primeFactors) :
    singleFactor (a*b) p = singleFactor a p := by
  have hh : p^2 ∣ a*b ↔ p^2 ∣ a :=
    ⟨((hc.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)).pow_left 2).dvd_of_dvd_mul_right,
      fun h => dvd_mul_of_dvd_left h _⟩
  simp only [singleFactor,hh]

theorem single_product (hc : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∏ p ∈ (a*b).primeFactors, singleFactor (a*b) p =
      (∏ p ∈ a.primeFactors, singleFactor a p) * ∏ p ∈ b.primeFactors, singleFactor b p := by
  rw [Nat.primeFactors_mul ha hb,prod_union hc.disjoint_primeFactors]
  congr 1
  · exact prod_congr rfl fun _ hp => single_left hc hp
  · rw [mul_comm a b]
    exact prod_congr rfl fun _ hp => single_left hc.symm hp

/-- Only primes occurring with exponent one change the quotient.
At p = 2 the corresponding factor is zero. -/
theorem primitive_product (q : ℕ) :
    (q:ℝ)*phiStar q = (q.totient:ℝ)^2 * ∏ p ∈ q.primeFactors, singleFactor q p := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.primeFactors_prime_pow (by omega) hp,prod_singleton]
      cases k with
      | zero =>
        rw [pow_one]
        have h₄ : 0 < (p:ℝ)-1 := by linarith
        have h₅ : ¬ p^2 ∣ p := by
          intro h
          have hh := Nat.le_of_dvd hp.pos h
          nlinarith [hp.one_lt]
        rw [phiStar_prime hp,Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,
          singleFactor,ite_eq_right h₅]
        push_cast
        field_simp
        ring
      | succ k =>
        rw [phiStar_prime_pow hp,Nat.totient_prime_pow_succ hp,
          singleFactor,ite_eq_left (Nat.pow_dvd_pow p (by omega : 2 ≤ k+1+1)),
          Nat.cast_mul,Nat.cast_sub hp.one_lt.le]
        push_cast
        simp only [pow_succ]
        ring
  | coprime a b ha hb hcop hia hib =>
    rw [phiStar_multiplicative.map_mul_of_coprime hcop,Nat.totient_mul hcop,
      single_product hcop (by omega) (by omega)]
    push_cast
    calc
      _ = ((a:ℝ)*phiStar a)*((b:ℝ)*phiStar b) := by ring
      _ = _ := by rw [hia,hib]; ring

theorem primitive_upper (q : ℕ) :
    (q:ℝ)*phiStar q ≤ (q.totient:ℝ)^2 := by
  rw [primitive_product]
  apply mul_le_of_le_one_right (sq_nonneg _)
  apply prod_le_one₀
  · intro p hp
    have hh : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    unfold singleFactor
    split_ifs
    · norm_num
    · exact sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith) (sq_nonneg _))
  · intro p _
    unfold singleFactor
    split_ifs
    · exact le_rfl
    · exact sub_le_self _ (by positivity)

theorem parity_upper (q : ℕ) [NeZero q] (σ : Sign) :
    q * (family q σ).card ≤ q.totient^2 := by
  have hh : (family q σ).card ≤ (primitive q).card := card_le_card (filter_subset _ _)
  have hl := primitive_upper q
  rw [phiStar_eq_card,Int.cast_natCast] at hl
  have hl' : q * (primitive q).card ≤ q.totient^2 := by exact_mod_cast hl
  exact (Nat.mul_le_mul_left q hh).trans hl'

theorem parity_equality : 4 * (family 4 Sign.odd).card = (4:ℕ).totient^2 := by
  rw [odd_singleton 4 (Or.inr rfl)]
  decide

/-- Two-sided bounds at each parity, including q = 1. Both constants
are attained. The units are counted by the ordinary totient. -/
theorem parity_sandwich (q : ℕ) [NeZero q] (σ : Sign)
    (h : 0 < (family q σ).card) :
    (15:ℝ)/64 * (q.totient:ℝ)^2 ≤ (q:ℝ)*(family q σ).card ∧
    (q:ℝ)*(family q σ).card ≤ (q.totient:ℝ)^2 := by
  have hl : 15 * (q.totient:ℝ)^2 ≤ 64 * (q:ℝ) * (family q σ).card := by
    exact_mod_cast totient_constant q σ h
  exact ⟨by linarith, by exact_mod_cast parity_upper q σ⟩

end
end PrimeVariance.Fractional
