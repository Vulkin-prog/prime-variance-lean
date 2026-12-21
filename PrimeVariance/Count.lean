module

public import PrimeVariance.Primitive
public import Mathlib.NumberTheory.ArithmeticFunction.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting primitive characters (§3)

A finite lower bound in terms of the divisor count will suffice for all the
power savings. It avoids any asymptotic formula for an Euler product.
-/

open Finset ArithmeticFunction
open scoped Classical Moebius zeta
noncomputable section
namespace PrimeVariance
@[expose] public section

/-- The arithmetic function φ* in the paper. -/
def phiStar : ArithmeticFunction ℤ := moebius * totient

theorem phiStar_multiplicative : phiStar.IsMultiplicative :=
  isMultiplicative_moebius.mul isMultiplicative_totient.natCast

theorem phiStar_eq (q : ℕ) :
    phiStar q = ∑ r ∈ q.divisors, moebius (q / r) * (r.totient : ℤ) := by
  rw [phiStar, ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal' (fun d r => moebius d * (r.totient : ℤ))

theorem sum_phiStar (q : ℕ) : ∑ r ∈ q.divisors, phiStar r = (q.totient : ℤ) := by
  rw [← coe_mul_zeta_apply, phiStar, mul_comm moebius, mul_assoc, moebius_mul_coe_zeta,
    mul_one, natCoe_apply, totient_apply]

@[simp] theorem phiStar_one : phiStar 1 = 1 := phiStar_multiplicative.map_one

theorem phiStar_prime_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    phiStar (p ^ (k + 1)) = ((p ^ (k + 1)).totient : ℤ) - (p ^ k).totient := by
  rw [← sum_phiStar, ← sum_phiStar, Nat.sum_divisors_prime_pow hp,
    Nat.sum_divisors_prime_pow hp, sum_range_succ _ (k + 1)]
  ring

theorem phiStar_prime {p : ℕ} (hp : p.Prime) : phiStar p = (p : ℤ) - 2 := by
  have := hp.one_lt
  simpa [Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, sub_sub] using
    phiStar_prime_pow_succ hp 0

theorem phiStar_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    phiStar (p ^ (k + 2)) = (p : ℤ) ^ k * ((p : ℤ) - 1) ^ 2 := by
  rw [phiStar_prime_pow_succ hp, Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hp]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one, pow_succ]
  ring

theorem phiStar_eq_card (q : ℕ) [NeZero q] : phiStar q = ((primitive q).card : ℤ) := by
  apply Int.cast_injective (α := ℂ)
  rw [phiStar_eq, Int.cast_sum, Int.cast_natCast]
  have h := gram_primitive (q := q) 1 1
  simpa [gram] using h.symm

theorem left_admissible {a b : ℕ} (hc : a.Coprime b) (h : a * b % 4 ≠ 2) : a % 4 ≠ 2 := by
  intro ha
  have hb : ¬2 ∣ b := fun he => (by
    have hh := Nat.dvd_gcd (show 2 ∣ a by omega) he
    rw [hc.gcd_eq_one] at hh
    omega)
  rw [Nat.mul_mod, ha] at h
  omega

theorem phiStar_eq_zero_of_mod_four {q : ℕ} (h : q % 4 = 2) : phiStar q = 0 := by
  have hcop : Nat.Coprime 2 (q / 2) := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  rw [show q = 2 * (q / 2) by omega, phiStar_multiplicative.map_mul_of_coprime hcop,
    phiStar_prime Nat.prime_two]
  norm_num

theorem phiStar_lower (q : ℕ) (h : q % 4 ≠ 2) :
    (q : ℤ) ≤ phiStar q * (q.divisors.card : ℤ) ^ 2 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    have hcard : (p ^ n).divisors.card = n + 1 := by
      rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hp]
    rw [hcard]
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero =>
        rw [pow_one] at h ⊢
        rw [phiStar_prime hp]
        have : (3 : ℤ) ≤ p := by omega
        norm_num
        linarith
      | succ k =>
        rw [phiStar_prime_pow hp]
        push_cast
        calc
          _ = (p : ℤ) ^ k * (p : ℤ) ^ 2 := pow_add _ _ _
          _ ≤ (p : ℤ) ^ k * (((p : ℤ) - 1) * (k + 1 + 1 + 1 : ℤ)) ^ 2 := by
            gcongr
            nlinarith
          _ = _ := by ring
  | coprime a b ha hb hcop hia hib =>
    have ia := hia (left_admissible hcop h)
    have ib := hib (left_admissible hcop.symm (by rwa [mul_comm]))
    rw [phiStar_multiplicative.map_mul_of_coprime hcop, hcop.card_divisors_mul,
      Nat.cast_mul, Nat.cast_mul]
    exact (mul_le_mul ia ib (by positivity) (le_trans (by positivity) ia)).trans_eq (by ring)

theorem primitive_empty {q : ℕ} [NeZero q] (h : q % 4 = 2) : primitive q = ∅ := by
  have he := phiStar_eq_zero_of_mod_four h
  rw [phiStar_eq_card, Int.natCast_eq_zero] at he
  exact card_eq_zero.mp he

/-- Only the divisors 1 and 2 can contribute to the difference of the two counts. -/
theorem parity_difference (q : ℕ) [NeZero q] :
    gram (primitive q) 1 (-1) =
      (moebius q : ℂ) + if 2 ∣ q then (moebius (q / 2) : ℂ) else 0 := by
  have h := gram_primitive (q := q) 1 (-1)
  rw [Units.val_one, Units.val_neg, Units.val_one] at h
  rw [h]
  have hi (r : ℕ) (hr : r ∈ q.divisors) :
      ((ZMod.cast (1 : ZMod q) : ZMod r) = ZMod.cast (-1 : ZMod q)) ↔ r = 1 ∨ r = 2 := by
    have hd := Nat.dvd_of_mem_divisors hr
    rw [ZMod.cast_one hd, ← ZMod.castHom_apply (h := hd) (-1), map_neg, map_one,
      eq_neg_iff_add_eq_zero, one_add_one_eq_two, ← Nat.cast_ofNat (n := 2),
      ZMod.natCast_eq_zero_iff, Nat.dvd_prime Nat.prime_two]
  calc
    _ = ∑ r ∈ q.divisors, ((if 1 = r then (moebius q : ℂ) else 0) +
              (if 2 = r then (moebius (q / 2) : ℂ) else 0)) := by
        refine sum_congr rfl fun r hr => ?_
        simp only [hi r hr]
        by_cases hr1 : r = 1
        · simp [hr1]
        by_cases hr2 : r = 2
        · simp [hr2, Nat.totient_prime Nat.prime_two]
        simp [hr1, hr2, Ne.symm hr1, Ne.symm hr2]
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, Nat.mem_divisors,
        and_iff_left (NeZero.ne q), one_dvd, ite_true]

/-- Exact signed correction to the primitive count, refining (3.2). -/
theorem twice_card_family (q : ℕ) [NeZero q] (σ : Sign) :
    (2 : ℂ) * (family q σ).card = (phiStar q : ℂ) +
      σ.val * ((moebius q : ℂ) + if 2 ∣ q then (moebius (q / 2) : ℂ) else 0) := by
  rw [← parity_difference, phiStar_eq_card, Int.cast_natCast]
  have h := gram_family_eq (q := q) σ 1 1
  have h1 (F : Finset (DC q)) : gram F 1 1 = F.card := by simp [gram]
  rw [h1, h1, eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), mul_comm] at h
  exact h

theorem norm_moebius_le (n : ℕ) : ‖(moebius n : ℂ)‖ ≤ 1 := by
  rcases moebius_eq_or n with h | h | h <;> simp [h]

theorem card_family_error (q : ℕ) [NeZero q] (σ : Sign) :
    |2 * ((family q σ).card : ℝ) - (primitive q).card| ≤ 2 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rw [twice_card_family, phiStar_eq_card, Int.cast_natCast, add_sub_cancel_left,
    norm_mul, Sign.norm, one_mul]
  refine (norm_add_le _ _).trans ?_
  have h2 : ‖(if 2 ∣ q then (moebius (q / 2) : ℂ) else 0)‖ ≤ 1 := by
    split
    · exact norm_moebius_le _
    · simp
  linarith [norm_moebius_le q]

theorem family_lower (q : ℕ) [NeZero q] (σ : Sign) (h : q % 4 ≠ 2) :
    (q : ℝ) ≤ (2 * ((family q σ).card : ℝ) + 2) * (q.divisors.card : ℝ) ^ 2 := by
  have hp := phiStar_lower q h
  rw [phiStar_eq_card] at hp
  have hq : (q : ℝ) ≤ (primitive q).card * (q.divisors.card : ℝ) ^ 2 := by exact_mod_cast hp
  apply hq.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith [(abs_le.mp (card_family_error q σ)).1]

end
end PrimeVariance
