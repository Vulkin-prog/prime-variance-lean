module

public import PrimeVariance.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small exceptional moduli and the sharp parity error in (3.2) -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Fractional
@[expose] public section

variable {q a b : ℕ}

theorem nonsquare_of_four (h : 4 ∣ q) : moebius q = 0 := by
  apply moebius_eq_zero_of_not_squarefree
  intro hs
  exact Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two h

/-- Only one term can remain. In the case q ≡ 2 mod 4 the whole
primitive family is empty. -/
theorem sharp_parity_error (q : ℕ) [NeZero q] (σ : Sign) :
    |2 * ((family q σ).card : ℝ) - (primitive q).card| ≤ 1 := by
  by_cases h : q % 4 = 2
  · simp [family,primitive_empty h]
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rw [twice_card_family, phiStar_eq_card, Int.cast_natCast, add_sub_cancel_left,
    norm_mul, Sign.norm, one_mul]
  by_cases he : 2 ∣ q
  · rw [ite_eq_left he,nonsquare_of_four (show 4 ∣ q by omega),Int.cast_zero,zero_add]
    exact norm_moebius_le _
  · rw [ite_eq_right he,add_zero]
    exact norm_moebius_le _

theorem primitive_pos (hq : 0 < q) (h : q%4 ≠ 2) : 1 ≤ phiStar q := by
  have hh := phiStar_lower q h
  by_contra! h'
  have ht := mul_nonpos_of_nonpos_of_nonneg (show phiStar q ≤ 0 by omega)
    (sq_nonneg (q.divisors.card:ℤ))
  omega

theorem small_primitive (q : ℕ) (hq : 0 < q) (h : q%4 ≠ 2)
    (hs : phiStar q ≤ 1) : q ∣ 12 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p n hp =>
    have hp₂ := hp.two_le
    cases n with
    | zero => simp
    | succ k =>
      cases k with
      | zero =>
        rw [pow_one] at h hs ⊢
        rw [phiStar_prime hp] at hs
        rw [show p=3 by omega]
        decide
      | succ k =>
        rw [phiStar_prime_pow hp] at hs
        have h₁ : (1:ℤ) ≤ (p:ℤ)^k := one_le_pow₀ (by omega)
        have h₂ : (1:ℤ) ≤ ((p:ℤ)-1)^2 := one_le_pow₀ (by omega)
        have h₃ : ((p:ℤ)-1)^2 ≤ 1 :=
          (le_mul_of_one_le_left (by positivity) h₁).trans hs
        have he : p=2 := by
          by_contra! h'
          have hp₃ : (3:ℤ) ≤ p := by omega
          nlinarith
        have hk : k=0 := by
          by_contra! hh
          have h₄ : (p:ℤ)^1 ≤ (p:ℤ)^k :=
            pow_le_pow_right₀ (by omega) (by omega)
          rw [pow_one] at h₄
          have h₅ := (le_mul_of_one_le_right (by positivity) h₂).trans hs
          omega
        rw [hk,he]
        decide
  | coprime a b ha hb hc ia ib =>
    have ha' := left_admissible hc h
    have hb' := left_admissible hc.symm (by rwa [mul_comm])
    have pa := primitive_pos (Nat.pos_of_mul_pos_right hq) ha'
    have pb := primitive_pos (Nat.pos_of_mul_pos_left hq) hb'
    rw [phiStar_multiplicative.map_mul_of_coprime hc] at hs
    have he := (le_mul_of_one_le_right (zero_le_one.trans pa) pb).trans hs
    have hf := (le_mul_of_one_le_left (zero_le_one.trans pb) pa).trans hs
    exact hc.mul_dvd_of_dvd_of_dvd
      (ia (Nat.pos_of_mul_pos_right hq) ha' he)
      (ib (Nat.pos_of_mul_pos_left hq) hb' hf)

theorem both_signs (q : ℕ) [NeZero q] (h : q%4 ≠ 2) (hd : ¬ q ∣ 12) (σ : Sign) :
    0 < (family q σ).card := by
  have hp : (1:ℤ) < phiStar q :=
    lt_of_not_ge (fun hs => hd (small_primitive q (NeZero.pos _) h hs))
  rw [phiStar_eq_card] at hp
  have hu : (1:ℝ) < (primitive q).card := by exact_mod_cast hp
  have hn : (0:ℝ) < (family q σ).card := by
    linarith [(abs_le.mp (sharp_parity_error q σ)).1]
  exact Nat.cast_pos.mp hn

theorem single_sign (q : ℕ) [NeZero q] (s : Sign) (h : phiStar q = 1)
    (hs : (moebius q : ℂ) + (if 2 ∣ q then (moebius (q/2):ℂ) else 0) = s.val) (σ : Sign) :
    (family q σ).card = if σ = s then 1 else 0 := by
  apply Nat.cast_injective (R := ℂ)
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [twice_card_family,h,hs]
  cases s <;> cases σ <;> norm_num [Sign.val]

theorem even_singleton (q : ℕ) [NeZero q] (h : q=1 ∨ q=12) (σ : Sign) :
    (family q σ).card = if σ = Sign.even then 1 else 0 := by
  apply single_sign
  · rcases h with rfl | rfl
    · exact phiStar_one
    · rw [show (12:ℕ) = 2^(0+2) * 3 by decide,
        phiStar_multiplicative.map_mul_of_coprime (by decide : (2^(0+2)).Coprime 3),
        phiStar_prime_pow Nat.prime_two,phiStar_prime Nat.prime_three]
      norm_num
  · rcases h with rfl | rfl
    · simp [Sign.val,isMultiplicative_moebius.map_one]
    · have h₆ : moebius (12/2) = 1 := by
        rw [show (12/2:ℕ)=2*3 by decide,
          isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 2 3),
          moebius_apply_prime Nat.prime_two,moebius_apply_prime Nat.prime_three]
        norm_num
      rw [nonsquare_of_four (by decide : 4∣12),h₆]
      norm_num [Sign.val]

theorem odd_singleton (q : ℕ) [NeZero q] (h : q=3 ∨ q=4) (σ : Sign) :
    (family q σ).card = if σ = Sign.odd then 1 else 0 := by
  apply single_sign
  · rcases h with rfl | rfl
    · norm_num [phiStar_prime Nat.prime_three]
    · rw [show (4:ℕ) = 2^(0+2) by decide,phiStar_prime_pow Nat.prime_two]
      norm_num
  · rcases h with rfl | rfl
    · rw [moebius_apply_prime Nat.prime_three]
      norm_num [Sign.val]
    · rw [nonsquare_of_four (by decide : 4∣4),show (4/2:ℕ)=2 by decide,
        moebius_apply_prime Nat.prime_two]
      norm_num [Sign.val]

/-- Both signs occur except in the two explicit lists and the excluded
residue class. The criterion works at q = 1 as well. -/
theorem nonempty_iff (q : ℕ) [NeZero q] (σ : Sign) :
    (family q σ).Nonempty ↔ q%4 ≠ 2 ∧
      ((q=1 ∨ q=12) → σ=Sign.even) ∧ ((q=3 ∨ q=4) → σ=Sign.odd) := by
  rw [← card_pos]
  by_cases h : q%4 = 2
  · simp [family,primitive_empty h,h]
  by_cases he : q=1 ∨ q=12
  · rw [even_singleton q he]
    have hn : ¬ (q=3 ∨ q=4) := by omega
    cases σ <;> simp [h,he,hn]
  by_cases ho : q=3 ∨ q=4
  · rw [odd_singleton q ho]
    cases σ <;> simp [h,he,ho]
  have hd : ¬ q ∣ 12 := by
    intro ht
    have hu := Nat.le_of_dvd (by decide : 0 < 12) ht
    have hq := NeZero.pos q
    interval_cases q <;> norm_num at *
  simp [both_signs q h hd σ,h,he,ho]

theorem third_of_total (q : ℕ) [NeZero q] (σ : Sign) (h : 0 < (family q σ).card) :
    phiStar q ≤ 3 * ((family q σ).card:ℤ) := by
  have hp : (1:ℝ) ≤ (family q σ).card := by exact_mod_cast h
  have hh : ((primitive q).card:ℝ) ≤ 3 * (family q σ).card := by
    linarith [(abs_le.mp (sharp_parity_error q σ)).1]
  rw [phiStar_eq_card]
  exact_mod_cast hh

end
end PrimeVariance.Fractional
