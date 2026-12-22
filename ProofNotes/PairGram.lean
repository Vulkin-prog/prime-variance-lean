module

public import ProofNotes.PairLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The residue functions for distinct squarefree moduli are orthogonal -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Pairs
@[expose] public section

variable {s t u : Finset ℕ} {n i j m p a b h : ℕ} {Z : ℝ}

def signal (h : ℕ) (s : Finset ℕ) : ℝ := ∏ p ∈ s, gain h p
def wave (h : ℕ) (s : Finset ℕ) (x : ℕ) : ℝ := ∏ p ∈ s, atom h p (x%p)

theorem signal_pos (h : ℕ) (hs : primeSet s) : 0 < signal h s :=
  prod_pos fun p hp => gain_pos h (hs p hp)

theorem wave_bound (hs : primeSet s) (h n : ℕ) : |wave h s n| ≤ modulus s := by
  rw [wave,abs_prod,modulus,Nat.cast_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => atom_abs _ _ (hs p hp)

theorem union_primes (hs : primeSet s) (ht : primeSet t) : primeSet (s ∪ t) :=
  fun p hp => (mem_union.mp hp).elim (hs p) (ht p)

theorem period_le (hs : primeSet s) :
    modulus (s ∪ t) ≤ modulus s * modulus t := by
  have hp := modulus_pos (s := s ∩ t) fun p h => hs p (mem_inter.mp h).1
  exact (Nat.le_mul_of_pos_right _ hp).trans_eq prod_union_inter

theorem square_period (h a : ℕ) (hs : primeSet s) :
    (∑ k ∈ range (modulus s), wave h s (a+k) * wave h s (a+k)) =
      modulus s * signal h s := by
  simp only [wave,← prod_mul_distrib]
  rw [period_sum hs (fun p i => atom h p i * atom h p i),modulus,
    Nat.cast_prod,signal,← prod_mul_distrib]
  exact prod_congr rfl fun p hp => local_square h (hs p hp)

def both (h : ℕ) (s t : Finset ℕ) (p i : ℕ) : ℝ :=
  (if p ∈ s then atom h p i else 1) * (if p ∈ t then atom h p i else 1)

theorem joint_wave (h x : ℕ) (s t : Finset ℕ) :
    wave h s x * wave h t x = ∏ p ∈ s ∪ t, both h s t p (x%p) := by
  simp only [both,prod_mul_distrib,prod_ite_mem,inter_eq_right.mpr subset_union_left,
    inter_eq_right.mpr subset_union_right,wave]

theorem different_period (h a : ℕ) (hs : primeSet s) (ht : primeSet t) (hne : s ≠ t) :
    (∑ k ∈ range (modulus (s ∪ t)), wave h s (a+k) * wave h t (a+k)) = 0 := by
  simp only [joint_wave]
  rw [period_sum (union_primes hs ht)]
  apply prod_eq_zero_iff.mpr
  by_cases hd : s ⊆ t
  · obtain ⟨p,hp,hq⟩ := not_subset.mp (show ¬t ⊆ s from fun h => hne (Subset.antisymm hd h))
    refine ⟨p,mem_union_right _ hp,?_⟩
    simpa only [both,hp,hq,ite_true,ite_false,one_mul] using local_zero h (ht p hp)
  · obtain ⟨p,hp,hq⟩ := not_subset.mp hd
    refine ⟨p,mem_union_left _ hp,?_⟩
    simpa only [both,hp,hq,ite_true,ite_false,mul_one] using local_zero h (hs p hp)

theorem gram_bound (h a N : ℕ) (hs : primeSet s) (ht : primeSet t)
    (hu : (modulus s:ℝ) ≤ Z) (hv : (modulus t:ℝ) ≤ Z) :
    (∑ k ∈ range N, wave h s (a+k) * wave h t (a+k)) ≤
      N * (if s = t then signal h s else 0) + Z^4 := by
  have hZ : 0 ≤ Z := le_trans (by positivity) hu
  have hper (b : ℕ) : (∑ k ∈ range (modulus (s ∪ t)), wave h s (b+k) * wave h t (b+k)) ≤
      (modulus (s ∪ t):ℝ) * (if s = t then signal h s else 0) := by
    by_cases he : s = t
    · subst t
      simp only [union_self,ite_true,square_period h b hs,le_refl]
    · rw [different_period h b hs ht he,ite_eq_right he,mul_zero]
  have hb (x : ℕ) : wave h s x * wave h t x ≤ Z^2 := by
    rw [sq]
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_mul ((wave_bound hs h x).trans hu) ((wave_bound ht h x).trans hv)
      (abs_nonneg _) hZ
  have hw : (modulus (s ∪ t):ℝ) ≤ Z^2 := by
    rw [sq]
    exact le_trans (by exact_mod_cast period_le (t := t) hs :
      (modulus (s ∪ t):ℝ) ≤ modulus s * (modulus t:ℝ))
      (mul_le_mul hu hv (by positivity) hZ)
  have he : 0 ≤ if s = t then signal h s else 0 := by
    split_ifs
    · exact (signal_pos h hs).le
    · exact le_rfl
  refine le_trans (period_upper (F := fun x => wave h s x * wave h t x)
    (modulus_pos (union_primes hs ht)) he (sq_nonneg Z) hb hper a N) ?_
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hw (sq_nonneg Z)).trans_eq (by ring))

end
end PrimeVariance.Pairs
