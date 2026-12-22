module

public import PrimeVariance.BandError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite residue average for a sieve on pairs of primes -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Pairs
@[expose] public section

variable {s t u : Finset ℕ} {n i j m p a b : ℕ} {F : ℕ → ℝ} {M : ℝ}

/-- A finite family of distinct primes. -/
def primeSet (s : Finset ℕ) : Prop := ∀ p ∈ s, Nat.Prime p

def modulus (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

theorem modulus_pos (hs : primeSet s) : 0 < modulus s :=
  prod_pos fun _ hp => (hs _ hp).pos

theorem modulus_unique (hs : primeSet s) (ht : primeSet t) (h : modulus s = modulus t) :
    s = t := by
  simpa only [modulus,Nat.primeFactors_prod hs,Nat.primeFactors_prod ht] using
    congrArg Nat.primeFactors h

theorem modulus_unit (hs : primeSet s) (hp : p.Prime) (hn : p ∉ s) :
    p.Coprime (modulus s) := by
  unfold modulus
  rw [Nat.coprime_prod_right_iff]
  exact fun q hq => (Nat.coprime_primes hp (hs q hq)).mpr (by rintro rfl; contradiction)

theorem blocks (f : ℕ → ℝ) (n m : ℕ) :
    (∑ k ∈ range (n*m), f k) = ∑ i ∈ range n, ∑ j ∈ range m, f (i*m+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem permute_block (hp : 0 < p) (hc : p.Coprime m)
    (a : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range p, f ((a+i*m)%p)) = ∑ i ∈ range p, f i := by
  let g (i : ℕ) := (a+i*m)%p
  have hi : Set.InjOn g ↑(range p) := by
    intro i hi j hj h
    have hh : Nat.ModEq p (a+i*m) (a+j*m) := h
    have he : Nat.ModEq p (i*m) (j*m) := Nat.ModEq.add_left_cancel (Nat.ModEq.refl a) hh
    exact (Nat.ModEq.cancel_right_of_coprime hc.gcd_eq_one he).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have he : (range p).image g = range p :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => mem_range.mpr (Nat.mod_lt _ hp))
      (card_image_iff.mpr hi).ge
  exact (sum_image hi).symm.trans (congrArg (fun s => ∑ i ∈ s, f i) he)

/-- A complete period of a product factors into its local sums, at any origin. -/
theorem period_sum (hs : primeSet s) (f : ℕ → ℕ → ℝ) (a : ℕ) :
    (∑ k ∈ range (modulus s), ∏ p ∈ s, f p ((a+k)%p)) =
      ∏ p ∈ s, ∑ i ∈ range p, f p i := by
  induction s using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p t hn ih =>
    have hp := hs p (mem_insert_self _ _)
    have ht : primeSet t := fun q hq => hs q (mem_insert_of_mem hq)
    have hq := modulus_unit ht hp hn
    have hr (q : ℕ) (h : q ∈ t) (i j : ℕ) :
        (a + (i*modulus t + j)) % q = (a+j)%q := by
      have hd : q ∣ modulus t := dvd_prod_of_mem _ h
      rw [show a+(i*modulus t+j) = a+j+i*modulus t by omega,
        Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd i),add_zero,Nat.mod_mod]
    rw [show modulus (insert p t) = p * modulus t by simp [modulus,hn],
      blocks,prod_insert hn,← ih ht,sum_comm,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← permute_block hp.pos hq (a+j) (f p),sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [prod_insert hn,show a+(i*modulus t+j) = a+j+i*modulus t by omega]
    refine congrArg (_ * ·) (prod_congr rfl fun q h => ?_)
    have h' := hr q h i j
    rw [show a+(i*modulus t+j) = a+j+i*modulus t by omega] at h'
    rw [h']

/-- Complete periods and one incomplete interval. -/
theorem period_upper {D : ℝ} (hm : 0 < m) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hb : ∀ a, F a ≤ M)
    (hs : ∀ a, (∑ k ∈ range m, F (a+k)) ≤ m*D)
    (a N : ℕ) :
    (∑ k ∈ range N, F (a+k)) ≤ N*D + m*M := by
  have he : N/m*m + N%m = N := by rw [Nat.mul_comm,Nat.div_add_mod]
  have hl : (N/m*m:ℕ) ≤ N := by omega
  have hr := Nat.mod_lt N hm
  conv_lhs =>
    arg 1
    rw [← he]
  rw [sum_range_add,blocks]
  refine add_le_add ?_ ?_
  · calc
      _ ≤ ∑ _i ∈ range (N/m), (m:ℝ)*D := by
        refine sum_le_sum fun i _ => ?_
        simpa only [add_assoc] using hs (a+i*m)
      _ = ((N/m*m:ℕ):ℝ)*D := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
      _ ≤ _ := by gcongr
  · refine (sum_le_sum (s := range (N%m)) (fun k _ => hb (a+(N/m*m+k)))).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) hM

end
end PrimeVariance.Pairs
