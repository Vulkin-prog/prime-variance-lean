module

public import ProofNotes.PairGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite upper bound sieve for two translates -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Pairs
@[expose] public section

variable {s t u : Finset ℕ} {n i j m p a b h : ℕ} {X Y Z : ℝ}

/-- Truncate the powerset at the given level. Each surviving subset
has its own positive squarefree integer modulus. -/
def cutoff (u : Finset ℕ) (Z : ℝ) :=
  u.powerset.filter (fun s => (modulus s:ℝ) ≤ Z)

def mass (h : ℕ) (u : Finset ℕ) (Z : ℝ) :=
  ∑ s ∈ cutoff u Z, signal h s

def probe (h : ℕ) (u : Finset ℕ) (Z : ℝ) (x : ℕ) :=
  ∑ s ∈ cutoff u Z, wave h s x

theorem included (hs : s ∈ cutoff u Z) : s ⊆ u :=
  mem_powerset.mp (mem_filter.mp hs).1

theorem subprimes (hu : primeSet u) (hs : s ⊆ u) : primeSet s :=
  fun p hp => hu p (hs hp)

theorem mass_one (h : ℕ) (hu : primeSet u) (hz : 1 ≤ Z) :
    1 ≤ mass h u Z := by
  have he : (∅ : Finset ℕ) ∈ cutoff u Z := by simp [cutoff,modulus,hz]
  simpa only [signal,prod_empty,mass] using
    (single_le_sum (f := signal h) (fun _ hs => (signal_pos h (subprimes hu (included hs))).le) he)

theorem cutoff_size (hu : primeSet u) (hz : 0 ≤ Z) : ((cutoff u Z).card:ℝ) ≤ Z := by
  have hh : Set.InjOn modulus ↑(cutoff u Z) := fun _ hs _ ht he =>
    modulus_unique (subprimes hu (included hs)) (subprimes hu (included ht)) he
  have he : (cutoff u Z).image modulus ⊆ Icc 1 ⌊Z⌋₊ := by
    refine image_subset_iff.mpr fun s hs => mem_Icc.mpr ⟨?_,?_⟩
    · exact modulus_pos (subprimes hu (included hs))
    · exact Nat.le_floor (mem_filter.mp hs).2
  have hc := card_le_card he
  rw [card_image_iff.mpr hh,Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact le_trans (by exact_mod_cast hc : ((cutoff u Z).card:ℝ) ≤ ⌊Z⌋₊) (Nat.floor_le hz)

theorem probe_square (h a N : ℕ) (hu : primeSet u) (hz : 0 ≤ Z) :
    (∑ k ∈ range N, probe h u Z (a+k) ^ 2) ≤ N * mass h u Z + Z^6 := by
  let S := cutoff u Z
  have he (x : ℕ) : probe h u Z x ^ 2 =
      ∑ s ∈ S, ∑ t ∈ S, wave h s x * wave h t x := by
    rw [sq,probe,sum_mul]
    exact sum_congr rfl fun s _ => mul_sum _ _ _
  simp only [he]
  rw [sum_comm]
  calc
    _ ≤ ∑ s ∈ S, ∑ t ∈ S, ((N:ℝ)*(if s = t then signal h s else 0)+Z^4) := by
      refine sum_le_sum fun s hs => ?_
      rw [sum_comm]
      exact sum_le_sum fun t ht => gram_bound h a N (subprimes hu (included hs))
        (subprimes hu (included ht)) (mem_filter.mp hs).2 (mem_filter.mp ht).2
    _ = N * mass h u Z + (S.card:ℝ)^2*Z^4 := by
      have hh (s : Finset ℕ) (hs : s ∈ S) :
          (∑ t ∈ S, ((N:ℝ)*(if s = t then signal h s else 0)+Z^4)) =
            N*signal h s + S.card*Z^4 := by
        rw [sum_add_distrib,← mul_sum,sum_ite_eq _ s (fun _ => signal h s),
          ite_eq_left hs,sum_const,nsmul_eq_mul]
      rw [sum_congr rfl hh,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
        ← mul_assoc (S.card:ℝ),← sq]
      rfl
    _ ≤ _ := by
      have hc : (S.card:ℝ) ≤ Z := cutoff_size hu hz
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (by positivity) hc 2) (by positivity : 0 ≤ Z^4)).trans_eq (by ring))

/-- Both primes are larger than the sieving primes. Only the smaller entry
is bounded above, so the estimate does not need h ≤ X. -/
def twins (h : ℕ) (X Y : ℝ) :=
  (initial X).filter (fun n : ℕ => Y < (n:ℝ) ∧ n.Prime ∧ (n+h).Prime)

theorem prime_no_factor (hp : p.Prime) (hn : n.Prime) (hl : p < n) :
    ¬p ∣ n := fun hd => hl.ne' ((hn.dvd_iff_eq hp.ne_one).mp hd)

theorem prime_signal (hu : primeSet u) (hb : ∀ p ∈ u, (p:ℝ) ≤ Y)
    (hn : n ∈ twins h X Y) (Z : ℝ) : probe h u Z (h+n) = mass h u Z := by
  obtain ⟨_,hl,hp,ht⟩ := mem_filter.mp hn
  refine sum_congr rfl fun s hs => prod_congr rfl fun p hh => ?_
  have hpu := included hs hh
  have hd : p < n := by exact_mod_cast lt_of_le_of_lt (hb p hpu) hl
  have heu := prime_no_factor (hu p hpu) ht (lt_of_lt_of_le hd (Nat.le_add_right _ h))
  rw [Nat.add_comm n h] at heu
  exact unblocked h n (prime_no_factor (hu p hpu) hp hd) heu

theorem initial_sum (f : ℕ → ℝ) (X : ℝ) :
    (∑ n ∈ initial X, f n) = ∑ k ∈ range ⌊X⌋₊, f (1+k) := by
  symm
  refine sum_nbij' (1+·) (·-1) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
    simp only [initial,mem_Icc,mem_range] <;> intros <;> omega

/-- An upper bound for genuine prime pairs, with an explicit finite-level loss. -/
theorem sift (h : ℕ) (hu : primeSet u) (hb : ∀ p ∈ u, (p:ℝ) ≤ Y)
    (hz : 1 ≤ Z) (hx : Z^6 ≤ X) :
    ((twins h X Y).card:ℝ) * mass h u Z ≤ 2*X := by
  have hm := mass_one h hu hz
  have h0 := zero_lt_one.trans_le hm
  have hz' := zero_le_one.trans hz
  have hx' := le_trans (by positivity) hx
  have hh : (∑ n ∈ twins h X Y, probe h u Z (h+n)^2) =
      (twins h X Y).card * mass h u Z ^ 2 := by
    rw [sum_congr rfl (fun n hn => congrArg (· ^ 2) (prime_signal hu hb hn Z)),
      sum_const,nsmul_eq_mul]
  apply le_of_mul_le_mul_right _ h0
  rw [mul_assoc,← sq,← hh]
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _ : twins h X Y ⊆ initial X) (fun _ _ _ => sq_nonneg _)) ?_
  rw [initial_sum]
  simp only [← Nat.add_assoc]
  refine le_trans (probe_square h (h+1) ⌊X⌋₊ hu hz') ?_
  have hl := mul_le_mul_of_nonneg_right (Nat.floor_le hx') h0.le
  have hr := mul_le_mul_of_nonneg_left hm hx'
  linarith

end
end PrimeVariance.Pairs
