module

public import ProofNotes.ExactParity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The optimal uniform divisor bound for an individual primitive parity -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Fractional
@[expose] public section

variable {q a b : ℕ}

theorem singleton_total (q : ℕ) [NeZero q] (σ : Sign)
    (h : 0 < (family q σ).card) (hd : q ∣ 12) :
    phiStar q = 1 := by
  have hc := (nonempty_iff q σ).mp (card_pos.mp h)
  have he : q=1 ∨ q=3 ∨ q=4 ∨ q=12 := by
    have hu := Nat.le_of_dvd (by decide : 0 < 12) hd
    have hq := NeZero.pos q
    have hh := hc.1
    interval_cases q <;> norm_num at *
  rcases he with rfl | rfl | rfl | rfl
  · exact phiStar_one
  · norm_num [phiStar_prime Nat.prime_three]
  · rw [show (4:ℕ) = 2^(0+2) by decide,phiStar_prime_pow Nat.prime_two]
    norm_num
  · rw [show (12:ℕ) = 2^(0+2) * 3 by decide,
      phiStar_multiplicative.map_mul_of_coprime (by decide : (2^(0+2)).Coprime 3),
      phiStar_prime_pow Nat.prime_two,phiStar_prime Nat.prime_three]
    norm_num

theorem propagate {a b : ℕ} (h : b%4 ≠ 2) (hc : a.Coprime b)
    (ha : 12 * (a:ℤ) ≤ 5 * phiStar a * (a.divisors.card:ℤ)^2) :
    12 * ((a*b:ℕ):ℤ) ≤ 5 * phiStar (a*b) * ((a*b).divisors.card:ℤ)^2 := by
  rw [hc.card_divisors_mul,phiStar_multiplicative.map_mul_of_coprime hc,
    Nat.cast_mul,Nat.cast_mul]
  have hb := phiStar_lower b h
  have ht := mul_le_mul ha hb (by positivity) (le_trans (by positivity) ha)
  convert ht using 1 <;> ring

/-- Apart from divisors of 12, one prime power already pays 12/5.
All other local factors can be bounded below by 1. -/
theorem improved_total (q : ℕ) (h : q%4 ≠ 2) (hd : ¬ q ∣ 12) :
    12 * (q:ℤ) ≤ 5 * phiStar q * (q.divisors.card:ℤ)^2 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    have hcard : (p ^ n).divisors.card = n + 1 := by
      rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hp]
    rw [hcard]
    have h₂ : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
    cases n with
    | zero => simp at hd
    | succ k =>
      cases k with
      | zero =>
        rw [pow_one] at h hd ⊢
        have h₃ : p ≠ 3 := fun he => hd (he ▸ (by decide : 3 ∣ 12))
        have h₄ : p ≠ 4 := by rintro rfl; exact hd (by decide)
        rw [phiStar_prime hp]
        norm_num
        omega
      | succ k =>
        rw [phiStar_prime_pow hp]
        push_cast
        have hi : 12 * (p:ℤ)^2 ≤ 5 * ((p:ℤ)-1)^2 * ((k:ℤ)+1+1+1)^2 := by
          by_cases he : p=2
          · have hk : k ≠ 0 := by rintro rfl; norm_num [he] at hd
            rw [he]
            have hh : (1:ℤ) ≤ k := by omega
            push_cast
            nlinarith
          have h₃ : (3:ℤ) ≤ p := by omega
          have hk : (9:ℤ) ≤ ((k:ℤ)+1+1+1)^2 := by nlinarith [(show (0:ℤ) ≤ k by positivity)]
          apply le_trans _ (mul_le_mul_of_nonneg_left hk (by positivity))
          nlinarith
        rw [pow_add]
        convert mul_le_mul_of_nonneg_left hi (show (0:ℤ) ≤ (p:ℤ)^k by positivity)
          using 1 <;> ring
  | coprime a b ha hb hc ia ib =>
    have ha' := left_admissible hc h
    have hb' := left_admissible hc.symm (by rwa [mul_comm])
    by_cases h₁ : a ∣ 12
    · have h₂ : ¬ b ∣ 12 := fun he => hd (hc.mul_dvd_of_dvd_of_dvd h₁ he)
      rw [mul_comm a b]
      exact propagate ha' hc.symm (ib hb' h₂)
    exact propagate hb' hc (ia ha' h₁)

/-- The factor 4 used asymptotically in §3 can be replaced by 5/4
at every modulus and sign for which the normalization makes sense. -/
theorem divisor_constant (q : ℕ) [NeZero q] (σ : Sign)
    (h : 0 < (family q σ).card) :
    4*q ≤ 5 * (family q σ).card * q.divisors.card^2 := by
  have ha := ((nonempty_iff q σ).mp (card_pos.mp h)).1
  suffices hh : 4*(q:ℤ) ≤ 5 * ((family q σ).card:ℤ) * (q.divisors.card:ℤ)^2 by
    exact_mod_cast hh
  by_cases hd : q ∣ 12
  · have hl := phiStar_lower q ha
    rw [singleton_total q σ h hd,one_mul] at hl
    have hu : (4:ℤ) ≤ 5 * (family q σ).card := by omega
    exact (mul_le_mul_of_nonneg_left hl (by decide : (0:ℤ) ≤ 4)).trans
      (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  have hl := improved_total q ha hd
  have hu := mul_le_mul_of_nonneg_right (third_of_total q σ h)
    (sq_nonneg (q.divisors.card:ℤ))
  linarith

theorem five_even : (family 5 Sign.even).card = 1 := by
  have h := twice_card_family 5 Sign.even
  rw [phiStar_prime Nat.prime_five,moebius_apply_prime Nat.prime_five] at h
  norm_num [Sign.val] at h
  apply Nat.cast_injective (R := ℂ)
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [h]

theorem divisor_equality :
    4*5 = 5 * (family 5 Sign.even).card * (5:ℕ).divisors.card^2 := by
  rw [five_even]
  decide

end
end PrimeVariance.Fractional
