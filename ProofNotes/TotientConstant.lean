module

public import ProofNotes.DivisorConstant
public import ProofNotes.PrimitiveFraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The optimal uniform totient bound for an individual primitive parity -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Fractional
@[expose] public section

open Endpoints
variable {q a b p : ℕ}

theorem correction_antitone {S T : Finset ℕ} (ht : S ⊆ T) :
    ∏ p ∈ T, correction p ≤ ∏ p ∈ S, correction p := by
  rw [← prod_sdiff ht]
  exact mul_le_of_le_one_left (prod_nonneg fun p _ => correction_nonneg p)
    (prod_le_one₀ (fun p _ => correction_nonneg p) (fun p _ => correction_le p))

/-- The extra factors 4 and 6 in the telescoping product are never
prime. Removing both is enough for the final constant. -/
theorem improved_product (q : ℕ) :
    75/128 ≤ ∏ p ∈ q.primeFactors, correction p := by
  let k := q+6
  have hk : 6 ≤ k := by unfold k; omega
  have hi : insert 4 (insert 6 q.primeFactors) ⊆ range (k+1) := by
    intro p hp
    simp only [mem_insert] at hp
    rw [mem_range]
    rcases hp with rfl | rfl | hp
    · omega
    · omega
    · have := Nat.le_of_mem_primeFactors hp
      unfold k
      omega
  have h₄ : 4 ∉ q.primeFactors :=
    fun h => (by decide : ¬ Nat.Prime 4) (Nat.prime_of_mem_primeFactors h)
  have h₆ : 6 ∉ q.primeFactors :=
    fun h => (by decide : ¬ Nat.Prime 6) (Nat.prime_of_mem_primeFactors h)
  have hh := correction_antitone hi
  rw [prod_insert (by simp [h₄]),prod_insert h₆,
    show correction 4 = 8/9 by norm_num [correction],
    show correction 6 = 24/25 by norm_num [correction],
    correction_product k (by omega)] at hh
  have hk' : (6:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 1/2 ≤ (k:ℝ)/(2*(k-1:ℝ)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  linarith

theorem small_factors (q : ℕ) (h : q%4 ≠ 2) (hs : phiStar q ≤ 3) :
    q.primeFactors ⊆ ({2,3,5} : Finset ℕ) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.primeFactors_prime_pow (by omega) hp,singleton_subset_iff]
      have hp₂ := hp.two_le
      have hp₄ : p ≠ 4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ hp)
      simp only [mem_insert,mem_singleton]
      cases k with
      | zero => rw [pow_one,phiStar_prime hp] at hs; omega
      | succ k =>
        rw [phiStar_prime_pow hp] at hs
        have h₁ : (1:ℤ) ≤ (p:ℤ)^k := one_le_pow₀ (by omega)
        have h₃ : ((p:ℤ)-1)^2 ≤ 3 :=
          (le_mul_of_one_le_left (by positivity) h₁).trans hs
        have h₅ : p<4 := by
          by_contra! h'
          have hp₃ : (4:ℤ) ≤ p := by omega
          nlinarith
        omega
  | coprime a b ha hb hc ia ib =>
    have ha' := left_admissible hc h
    have hb' := left_admissible hc.symm (by rwa [mul_comm])
    have pa := primitive_pos (show 0 < a by omega) ha'
    have pb := primitive_pos (show 0 < b by omega) hb'
    rw [phiStar_multiplicative.map_mul_of_coprime hc] at hs
    have he := (le_mul_of_one_le_right (zero_le_one.trans pa) pb).trans hs
    have hf := (le_mul_of_one_le_left (zero_le_one.trans pb) pa).trans hs
    rw [Nat.primeFactors_mul (by omega) (by omega)]
    exact union_subset (ia ha' he) (ib hb' hf)

theorem two_fifths (q : ℕ) [NeZero q] (σ : Sign)
    (h : 4 ≤ phiStar q) :
    2 * phiStar q ≤ 5 * ((family q σ).card:ℤ) := by
  have hh : ((primitive q).card:ℝ) ≤ 2*((family q σ).card:ℝ)+1 := by
    linarith [(abs_le.mp (sharp_parity_error q σ)).1]
  have hi : ((primitive q).card:ℤ) ≤ 2*((family q σ).card:ℤ)+1 := by exact_mod_cast hh
  rw [phiStar_eq_card] at h ⊢
  omega

/-- 15/64 times the square of the totient is a lower bound for
q times the size of either nonempty primitive parity. -/
theorem totient_constant (q : ℕ) [NeZero q] (σ : Sign)
    (h : 0 < (family q σ).card) :
    15 * q.totient^2 ≤ 64 * q * (family q σ).card := by
  have ha := ((nonempty_iff q σ).mp (card_pos.mp h)).1
  have hc := corrected_count q ha
  have hq : (0:ℝ) ≤ q := by positivity
  suffices hh : 15 * (q.totient:ℝ)^2 ≤ 64 * (q:ℝ) * (family q σ).card by
    exact_mod_cast hh
  rcases le_or_gt 4 (phiStar q) with h₄ | h₃
  · have hl := mul_le_mul_of_nonneg_left (improved_product q) (sq_nonneg (q.totient:ℝ))
    have hu : 2 * (phiStar q:ℝ) ≤ 5 * (family q σ).card := by
      exact_mod_cast two_fifths q σ h₄
    linarith only [hc,hl,mul_le_mul_of_nonneg_left hu hq]
  · have ht := correction_antitone (small_factors q ha (by omega))
    rw [show (∏ p ∈ ({2,3,5} : Finset ℕ), correction p) = 45/64 by
      norm_num [correction]] at ht
    have hl := mul_le_mul_of_nonneg_left ht (sq_nonneg (q.totient:ℝ))
    have hu : (phiStar q:ℝ) ≤ 3 * (family q σ).card := by
      exact_mod_cast third_of_total q σ h
    linarith only [hc,hl,mul_le_mul_of_nonneg_left hu hq]

theorem fifteen_odd : (family 15 Sign.odd).card = 1 := by
  have hc : Nat.Coprime 3 5 := by decide
  have hp : phiStar 15 = 3 := by
    rw [show (15:ℕ)=3*5 by decide,phiStar_multiplicative.map_mul_of_coprime hc,
      phiStar_prime Nat.prime_three,phiStar_prime Nat.prime_five]
    norm_num
  have hm : moebius 15 = 1 := by
    rw [show (15:ℕ)=3*5 by decide,isMultiplicative_moebius.map_mul_of_coprime hc,
      moebius_apply_prime Nat.prime_three,moebius_apply_prime Nat.prime_five]
    norm_num
  have h := twice_card_family 15 Sign.odd
  rw [hp,hm] at h
  norm_num [Sign.val] at h
  apply Nat.cast_injective (R := ℂ)
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [h]

theorem totient_equality :
    15 * (15:ℕ).totient^2 = 64 * 15 * (family 15 Sign.odd).card := by
  rw [fifteen_odd]
  decide

end
end PrimeVariance.Fractional
