module

public import ProofNotes.RowAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A quadratic error in place of the sixth power of the level -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

variable {f : ℕ → ℝ} {ι : Type*} {S : Finset ι} {P : ι → Finset ℕ} {g : ι → ℝ}

theorem product_rows (hu : primeSet u) (hf : localBounds f u) (hd : 0 ≤ D)
    (h : controlled S P g u f D E) (hs : s ∈ cutoff u R) (ht : t ∈ cutoff u R) :
    (∑ x ∈ S, g x * (row f s (P x) * row f t (P x))) ≤
      D*(if s = t then signal 0 s else 0)+rowCost f s*rowCost f t*E := by
  have hi := included hs
  have hj := included ht
  have hs₀ := signal_pos 0 (subprimes hu hi)
  have ht₀ := signal_pos 0 (subprimes hu hj)
  rw [sum_two_rows]
  apply (mul_le_mul_of_nonneg_left (row_error h hi hj) (mul_nonneg hs₀.le ht₀.le)).trans
  rw [mul_add,mul_left_comm _ D,← mul_assoc _ _ E,mul_mul_mul_comm (signal 0 s)]
  apply add_le_add (mul_le_mul_of_nonneg_left (normalized hu hf hi hj) hd)
  rfl

theorem quadratic_error (hu : primeSet u) (hf : localBounds f u) (hd : 0 ≤ D) (he : 0 ≤ E)
    (h : controlled S P g u f D E) (hR : 0 ≤ R) :
    (∑ x ∈ S, g x * detector f u R (P x)^2) ≤ D*Pairs.mass 0 u R + (R*Real.exp 2)^2*E := by
  let V := cutoff u R
  have hh (x : ι) : g x * detector f u R (P x)^2 =
      ∑ s ∈ V, ∑ t ∈ V, g x * (row f s (P x) * row f t (P x)) := by
    rw [sq,detector,sum_mul,mul_sum]
    exact sum_congr rfl fun s _ => by rw [mul_sum,mul_sum]
  simp only [hh]
  rw [sum_comm]
  calc
    _ ≤ ∑ s ∈ V, ∑ t ∈ V, (D*(if s = t then signal 0 s else 0)+rowCost f s*rowCost f t*E) := by
      refine sum_le_sum fun s hs => ?_
      rw [sum_comm]
      exact sum_le_sum fun t ht => product_rows hu hf hd h hs ht
    _ = D*Pairs.mass 0 u R + (∑ s ∈ V, rowCost f s)^2*E := by
      have hi (s : Finset ℕ) (hs : s ∈ V) :
          (∑ t ∈ V, (D*(if s=t then signal 0 s else 0)+rowCost f s*rowCost f t*E)) =
            D*signal 0 s + rowCost f s*(∑ t ∈ V, rowCost f t)*E := by
        rw [sum_add_distrib,← mul_sum,sum_ite_eq _ s (fun _ => signal 0 s),
          ite_eq_left hs,← sum_mul,← mul_sum]
      rw [sum_congr rfl hi,sum_add_distrib,← mul_sum,← sum_mul,← sum_mul,← sq]
      rfl
    _ ≤ _ := by
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ he)
      exact pow_le_pow_left₀ (sum_nonneg fun _ hs => row_cost_nonneg hu f (included hs))
        (sum_row_cost hu hf hR) 2

/-- Upper bound for an arbitrary subset with no missing prime factor. -/
theorem sift_quadratic {T : Finset ι} (ht : T ⊆ S) (hp : ∀ x ∈ T, P x = ∅)
    (hg : ∀ x ∈ S, 0 ≤ g x) (hu : primeSet u) (hf : localBounds f u) (hd : 0 ≤ D) (he : 0 ≤ E)
    (h : controlled S P g u f D E) (hR : 0 ≤ R) :
    (∑ x ∈ T, g x) * Pairs.mass 0 u R ^ 2 ≤ D*Pairs.mass 0 u R + (R*Real.exp 2)^2*E := by
  apply le_trans _ (quadratic_error hu hf hd he h hR)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (fun x hx _ => mul_nonneg (hg x hx)
    (sq_nonneg (detector f u R (P x)))))
  rw [sum_mul]
  exact sum_le_sum fun x hx => by simp only [hp x hx,detector,row_empty,Pairs.mass,le_refl]

end
end PrimeVariance.ConductorSieve
