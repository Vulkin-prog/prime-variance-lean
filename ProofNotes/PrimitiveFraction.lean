module

public import ProofNotes.WindowPNT
public import PrimeVariance.Divisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform elementary lower bound on the primitive proportion -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.Endpoints
@[expose] public section

open Pairs Unweighted Mixed BandOverlap

variable {x X Y Z C A D ε δ : ℝ} {S T : Finset ℕ} {d h n m p q : ℕ}
variable {g : ℕ → ℕ} {w : ℕ → ℝ} {c : ℕ → ℂ}

def correction (n : ℕ) : ℝ :=
  if 3 ≤ n then 1-1/((n:ℝ)-1)^2 else 1

theorem correction_le (n : ℕ) : correction n ≤ 1 := by
  unfold correction
  split_ifs
  · exact sub_le_self _ (by positivity)
  · exact le_rfl

theorem correction_nonneg (n : ℕ) : 0 ≤ correction n := by
  unfold correction
  split_ifs with h
  · have hn : (3:ℝ) ≤ n := by exact_mod_cast h
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith) (sq_nonneg _))
  · exact zero_le_one

theorem correction_product (n : ℕ) (hn : 2 ≤ n) :
    ∏ k ∈ range (n+1), correction k = n/(2*((n:ℝ)-1)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [prod_range_succ,correction]
  | succ n hn ih =>
    have he : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hp : (0:ℝ) < n := by linarith
    have hn' : 0 < (n:ℝ)-1 := by linarith
    rw [prod_range_succ,ih,correction,ite_eq_left (by omega : 3 ≤ n+1)]
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

theorem correction_lower (q : ℕ) :
    1/2 ≤ ∏ p ∈ q.primeFactors, correction p := by
  let k := q+2
  have hk : 2 ≤ k := by unfold k; omega
  have hi : q.primeFactors ⊆ range (k+1) := fun p hp => mem_range.mpr
    (by have := Nat.le_of_mem_primeFactors hp; unfold k; omega)
  let T := range (k+1) \ q.primeFactors
  have ht : ∏ p ∈ T, correction p ≤ 1 :=
    prod_le_one₀ (fun p _ => correction_nonneg p) (fun p _ => correction_le p)
  apply le_trans (b := ∏ p ∈ range (k+1), correction p)
  · rw [correction_product _ hk]
    have hn : (2:ℝ) ≤ k := by exact_mod_cast hk
    rw [le_div_iff₀ (by linarith)]
    linarith
  rw [← prod_sdiff hi]
  exact mul_le_of_le_one_left (prod_nonneg fun p _ => correction_nonneg p) ht

theorem corrected_count (q : ℕ) (h : q%4 ≠ 2) :
    (q.totient:ℝ)^2 * (∏ p ∈ q.primeFactors, correction p) ≤ (q:ℝ)*phiStar q := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    cases n with
    | zero => simp [phiStar_multiplicative.map_one]
    | succ k =>
      rw [Nat.primeFactors_prime_pow (by omega) hp,prod_singleton]
      cases k with
      | zero =>
        rw [pow_one] at h ⊢
        have h₃ : 3 ≤ p := by have := hp.two_le; omega
        have h₄ : 0 < (p:ℝ)-1 := by linarith
        rw [phiStar_prime hp,Nat.totient_prime hp,Nat.cast_sub hp.one_lt.le,
          correction,ite_eq_left h₃]
        push_cast
        exact le_of_eq (by field_simp; ring)
      | succ k =>
        rw [phiStar_prime_pow hp,Nat.totient_prime_pow_succ hp]
        refine (mul_le_of_le_one_right (sq_nonneg _) (correction_le p)).trans_eq ?_
        rw [Nat.cast_mul,Nat.cast_sub hp.one_lt.le]
        push_cast
        simp only [pow_succ]
        ring
  | coprime a b ha hb hcop hia hib =>
    have ia := hia (left_admissible hcop h)
    have ib := hib (left_admissible hcop.symm (by rwa [mul_comm]))
    rw [phiStar_multiplicative.map_mul_of_coprime hcop,Nat.totient_mul hcop,
      Nat.primeFactors_mul (by omega) (by omega),prod_union hcop.disjoint_primeFactors]
    push_cast
    apply le_trans (b := ((a.totient:ℝ)^2 * ∏ p ∈ a.primeFactors, correction p) *
      ((b.totient:ℝ)^2 * ∏ p ∈ b.primeFactors, correction p)) (le_of_eq (by ring))
    exact (mul_le_mul ia ib (mul_nonneg (sq_nonneg _)
      (prod_nonneg fun p _ => correction_nonneg p))
      (le_trans (mul_nonneg (sq_nonneg _) (prod_nonneg fun p _ => correction_nonneg p)) ia)).trans_eq
        (by ring)

/-- For q admissible, φ*(q)/φ(q) ≥ φ(q)/(2q). -/
theorem proportion (q : ℕ) [NeZero q] (h4 : q%4 ≠ 2) :
    (q.totient:ℝ)^2 ≤ 2*q*(primitive q).card := by
  have ht := corrected_count q h4
  rw [phiStar_eq_card,Int.cast_natCast] at ht
  linarith [mul_le_mul_of_nonneg_left (correction_lower q) (sq_nonneg (q.totient:ℝ))]

theorem parity_size [NeZero q] (h4 : q%4 ≠ 2) {σ : Sign} (hσ : 0 < (family q σ).card) :
    (q:ℝ) ≤ 8 * ((q:ℝ)/q.totient)^2 * (family q σ).card := by
  have hp := totient_pos q
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have h₁ := (abs_le.mp (card_family_error q σ)).1
  have h₂ : (1:ℝ) ≤ (family q σ).card := by exact_mod_cast hσ
  have h₃ : ((primitive q).card:ℝ) ≤ 4*(family q σ).card := by linarith
  field_simp
  nlinarith only [proportion q h4,mul_le_mul_of_nonneg_left h₃ hq.le]

end
end PrimeVariance.Endpoints
