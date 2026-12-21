module

public import PrimeVariance.Gauss
public import PrimeVariance.Farey
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Large sieve with a fixed factor (Lemma 4.1)

The bound holds for every subfamily of primitive characters with distinct
moduli s a, for fixed a and 1 ≤ s ≤ 2 S. Different characters at a common
modulus are allowed. The same constant works for the adjoint.
-/

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace LargeSieve

variable {ι : Type*} (q : ι → ℕ)

abbrev Characters := Σ i : ι, ↥(primitive (q i))

/-- The matrix of primitive characters, indexed by conductor and character. -/
def kernel (u : Characters q) (m : ℤ) : ℂ := u.2.val m

variable [Fintype ι] [∀ i, NeZero (q i)]

/-- A common-multiple version. The pairwise bound only needs to hold for
some common multiple of the denominators. -/
theorem sieve {B M : ℝ} (hq : Function.Injective q) (hB : Farey.CommonBound q B)
    (hB₀ : 0 ≤ B) (hM : 1 ≤ M) (t : Finset ℤ) (b : ℤ)
    (ht : ∀ m ∈ t, b ≤ m ∧ (m : ℝ) ≤ b + M) :
    SieveBound univ t (kernel q) (28 * M + 4 * B) := by
  intro z
  refine le_trans ?_ (Farey.sieve q hq hB hB₀ hM t b ht z)
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  refine sum_le_sum fun i _ => ?_
  have h := multiplicative_to_additive (q i) t z
  rw [sum_subtype (primitive (q i)) (fun _ => Iff.rfl)] at h
  exact h

end LargeSieve

open LargeSieve

/-- Lemma 4.1. A fixed factor a dividing e and varying factors s ≤ 2 S.
All remaining support conditions may be imposed by the subfamily F.
We allow arbitrary finite subsets of the interval [b,b+M] in ℤ. -/
theorem lemma_4_1 {ι : Type*} [Fintype ι] (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hs : Function.Injective s) {S : ℝ} (hS : 0 ≤ S) (hsS : ∀ i, (s i : ℝ) ≤ 2 * S)
    {a e : ℕ} [NeZero a] [NeZero e] (ha : a ∣ e)
    (F : Finset (Characters (fun i => s i * a)))
    {M : ℝ} (hM : 1 ≤ M) (t : Finset ℤ) (b : ℤ)
    (ht : ∀ m ∈ t, b ≤ m ∧ (m : ℝ) ≤ b + M) :
    SieveBound F t (kernel (fun i => s i * a)) (28 * M + 16 * S ^ 2 * e) ∧
    SieveBound t F (fun m u => conj (kernel (fun i => s i * a) u m))
      (28 * M + 16 * S ^ 2 * e) := by
  have ha0 := NeZero.pos a
  have he0 := NeZero.pos e
  have hM0 : 0 < M := by linarith
  have hq : Function.Injective (fun i => s i * a) :=
    fun _ _ h => hs (Nat.eq_of_mul_eq_mul_right ha0 h)
  have hc : Farey.CommonBound (fun i => s i * a) (4 * S ^ 2 * e) := by
    intro i j
    have hi := NeZero.pos (s i)
    have hj := NeZero.pos (s j)
    refine ⟨s i * s j * a, by positivity, ?_, ?_, ?_⟩
    · push_cast
      have ha' : (a : ℝ) ≤ e := by exact_mod_cast Nat.le_of_dvd he0 ha
      rw [show 4 * S ^ 2 * e = (2 * S) * (2 * S) * e by ring]
      exact mul_le_mul (mul_le_mul (hsS i) (hsS j) (by positivity) (by positivity))
        ha' (by positivity) (by positivity)
    · exact ⟨s j, by ring⟩
    · exact ⟨s i, by ring⟩
  have h := (LargeSieve.sieve _ hq hc (by positivity) hM t b ht).subset (subset_univ F)
  rw [show 28 * M + 4 * (4 * S ^ 2 * e) = 28 * M + 16 * S ^ 2 * e by ring] at h
  exact ⟨h, h.adjoint (by positivity)⟩

end
end PrimeVariance
