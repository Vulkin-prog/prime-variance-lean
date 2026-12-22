module

public import ProofNotes.ConductorBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Perturbation of the orthogonal model by errors in the level masses -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

variable {f : ℕ → ℝ} {ι : Type*} {S : Finset ι} {P : ι → Finset ℕ} {g : ι → ℝ}

/-- The measured mass where all primes in s are missing from the conductor. -/
def observed (S : Finset ι) (P : ι → Finset ℕ) (g : ι → ℝ) (s : Finset ℕ) :=
  ∑ x ∈ S, if s ⊆ P x then g x else 0

def undivided (f : ℕ → ℝ) (s v : Finset ℕ) :=
  ∑ i ∈ s.powerset, if i ⊆ v then signed f i else 0

def row (f : ℕ → ℝ) (s v : Finset ℕ) := signal 0 s * undivided f s v

theorem row_empty (f : ℕ → ℝ) (s : Finset ℕ) : row f s ∅ = signal 0 s := by
  have hh : undivided f s ∅ = 1 := by
    rw [undivided,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp [signed]
    · intro i _ h
      rw [ite_eq_right (by simpa using h)]
  rw [row,hh,mul_one]

theorem sum_two_rows (S : Finset ι) (P : ι → Finset ℕ) (g : ι → ℝ) (s t : Finset ℕ)
    (f : ℕ → ℝ) :
    (∑ x ∈ S, g x * (row f s (P x) * row f t (P x))) =
      signal 0 s * signal 0 t *
        ∑ i ∈ s.powerset, ∑ j ∈ t.powerset, signed f i * signed f j * observed S P g (i ∪ j) := by
  have he (x : ι) : g x * (row f s (P x) * row f t (P x)) =
      signal 0 s * signal 0 t * (g x * (undivided f s (P x) * undivided f t (P x))) := by
    unfold row
    ring
  simp only [he,← mul_sum]
  congr 1
  have hu (x : ι) :
      g x * (undivided f s (P x) * undivided f t (P x)) =
        ∑ i ∈ s.powerset, ∑ j ∈ t.powerset, signed f i * signed f j *
          (if i ∪ j ⊆ P x then g x else 0) := by
    rw [undivided,undivided,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [union_subset_iff]
    by_cases h : i ⊆ P x <;> by_cases h' : j ⊆ P x <;> simp [h,h',mul_comm]
  simp only [hu]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => (mul_sum _ _ _).symm

def controlled (S : Finset ι) (P : ι → Finset ℕ) (g : ι → ℝ)
    (u : Finset ℕ) (f : ℕ → ℝ) (D E : ℝ) :=
  ∀ s ⊆ u, |observed S P g s - D*productLaw f s| ≤ E

theorem row_error (h : controlled S P g u f D E) (hs : s ⊆ u) (ht : t ⊆ u) :
    (∑ i ∈ s.powerset, ∑ j ∈ t.powerset, signed f i * signed f j * observed S P g (i ∪ j)) ≤
      D*correlation f s t +
        (∑ i ∈ s.powerset, |signed f i|)*(∑ j ∈ t.powerset, |signed f j|)*E := by
  rw [correlation, mul_sum,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hw := h (i ∪ j) (union_subset ((mem_powerset.mp hi).trans hs)
    ((mem_powerset.mp hj).trans ht))
  have he := (le_abs_self (signed f i*signed f j *
    (observed S P g (i ∪ j)-D*productLaw f (i ∪ j))))
  rw [abs_mul,abs_mul] at he
  have hh := he.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  linarith

theorem pair_bound (hu : primeSet u) (hf : localBounds f u) (hd : 0 ≤ D) (he : 0 ≤ E)
    (h : controlled S P g u f D E) (hs : s ∈ cutoff u R) (ht : t ∈ cutoff u R) :
    (∑ x ∈ S, g x * (row f s (P x) * row f t (P x))) ≤
      D*(if s = t then signal 0 s else 0)+R^4*E := by
  have hi := included hs
  have hj := included ht
  have hs₀ := signal_pos 0 (subprimes hu hi)
  have ht₀ := signal_pos 0 (subprimes hu hj)
  rw [sum_two_rows]
  apply (mul_le_mul_of_nonneg_left (row_error h hi hj) (mul_nonneg hs₀.le ht₀.le)).trans
  rw [mul_add,mul_left_comm _ D,← mul_assoc _ _ E,mul_mul_mul_comm (signal 0 s)]
  apply add_le_add (mul_le_mul_of_nonneg_left (normalized hu hf hi hj) hd)
  have hh {v : Finset ℕ} (hv : v ∈ cutoff u R) :
      signal 0 v * ∑ i ∈ v.powerset, |signed f i| ≤ R^2 :=
    (row_bound hu hf (included hv)).trans
      (pow_le_pow_left₀ (by positivity) (mem_filter.mp hv).2 2)
  rw [show R^4 = R^2*R^2 by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hh hs) (hh ht) (by positivity)
    (sq_nonneg _)) he

def detector (f : ℕ → ℝ) (u : Finset ℕ) (R : ℝ) (v : Finset ℕ) :=
  ∑ s ∈ cutoff u R, row f s v

theorem square_bound (hu : primeSet u) (hf : localBounds f u) (hd : 0 ≤ D) (he : 0 ≤ E)
    (h : controlled S P g u f D E) (hR : 0 ≤ R) :
    (∑ x ∈ S, g x * detector f u R (P x)^2) ≤ D*Pairs.mass 0 u R + R^6*E := by
  let V := cutoff u R
  have hh (x : ι) : g x * detector f u R (P x)^2 =
      ∑ s ∈ V, ∑ t ∈ V, g x * (row f s (P x) * row f t (P x)) := by
    rw [sq,detector,sum_mul,mul_sum]
    exact sum_congr rfl fun s _ => by rw [mul_sum,mul_sum]
  simp only [hh]
  rw [sum_comm]
  calc
    _ ≤ ∑ s ∈ V, ∑ t ∈ V, (D*(if s = t then signal 0 s else 0)+R^4*E) := by
      refine sum_le_sum fun s hs => ?_
      rw [sum_comm]
      exact sum_le_sum fun t ht => pair_bound hu hf hd he h hs ht
    _ = D*Pairs.mass 0 u R + (V.card:ℝ)^2*(R^4*E) := by
      have hi (s : Finset ℕ) (hs : s ∈ V) :
          (∑ t ∈ V, (D*(if s=t then signal 0 s else 0)+R^4*E)) =
            D*signal 0 s + V.card*(R^4*E) := by
        rw [sum_add_distrib,← mul_sum,sum_ite_eq _ s (fun _ => signal 0 s),
          ite_eq_left hs,sum_const,nsmul_eq_mul]
      rw [sum_congr rfl hi,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
        ← mul_assoc (V.card:ℝ),← sq]
      rfl
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (cutoff_size hu hR) 2)
        (by positivity : 0 ≤ R^4*E)).trans_eq (by ring)

/-- Upper bound for an arbitrary subset with no missing prime factor. -/
theorem sift {T : Finset ι} (ht : T ⊆ S) (hp : ∀ x ∈ T, P x = ∅)
    (hg : ∀ x ∈ S, 0 ≤ g x) (hu : primeSet u) (hf : localBounds f u) (hd : 0 ≤ D) (he : 0 ≤ E)
    (h : controlled S P g u f D E) (hR : 0 ≤ R) :
    (∑ x ∈ T, g x) * Pairs.mass 0 u R ^ 2 ≤ D*Pairs.mass 0 u R + R^6*E := by
  apply le_trans _ (square_bound hu hf hd he h hR)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (fun x hx _ => mul_nonneg (hg x hx)
    (sq_nonneg (detector f u R (P x)))))
  rw [sum_mul]
  exact sum_le_sum fun x hx => by simp only [hp x hx,detector,row_empty,Pairs.mass,le_refl]

end
end PrimeVariance.ConductorSieve
