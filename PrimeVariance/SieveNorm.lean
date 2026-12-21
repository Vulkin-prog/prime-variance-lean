module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite operator inequalities for the large sieve -/

open Finset
open scoped ComplexConjugate
noncomputable section
namespace PrimeVariance
@[expose] public section

variable {ι κ : Type*}

theorem cauchy_sum (s : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ s, a i * b i‖ ^ 2 ≤
      (∑ i ∈ s, ‖a i‖ ^ 2) * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq s _ _

/-- Operator norm squared at most C, with the input index on the right. -/
def SieveBound (s : Finset ι) (t : Finset κ) (K : ι → κ → ℂ) (C : ℝ) : Prop :=
  ∀ z : κ → ℂ, ∑ i ∈ s, ‖∑ j ∈ t, z j * K i j‖ ^ 2 ≤ C * ∑ j ∈ t, ‖z j‖ ^ 2

namespace SieveBound
variable {s : Finset ι} {t : Finset κ} {K : ι → κ → ℂ} {C : ℝ}

theorem mono (h : SieveBound s t K C) {D : ℝ} (hd : C ≤ D) : SieveBound s t K D := by
  intro z
  exact (h z).trans (mul_le_mul_of_nonneg_right hd (sum_nonneg fun _ _ => sq_nonneg _))

theorem subset (h : SieveBound s t K C) {u : Finset ι} (hu : u ⊆ s) :
    SieveBound u t K C := by
  intro z
  exact (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)).trans (h z)

/-- The transpose has the same bound, by testing against the conjugate of its output. -/
theorem transpose (h : SieveBound s t K C) (hC : 0 ≤ C) :
    SieveBound t s (fun j i => K i j) C := by
  intro z
  let p (j : κ) := ∑ i ∈ s, z i * K i j
  let w (i : ι) := ∑ j ∈ t, conj (p j) * K i j
  have he : ∑ i ∈ s, z i * w i = ((∑ j ∈ t, ‖p j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [w, mul_sum]
    rw [sum_comm, Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    unfold p
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have ht := cauchy_sum s z w
  rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs] at ht
  have hm : (∑ i ∈ s, ‖w i‖ ^ 2) ≤ C * ∑ j ∈ t, ‖p j‖ ^ 2 := by
    simpa only [w, Complex.norm_conj] using h (fun j => conj (p j))
  have hz : 0 ≤ ∑ i ∈ s, ‖z i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  change (∑ j ∈ t, ‖p j‖ ^ 2) ≤ _
  by_cases hp : 0 < ∑ j ∈ t, ‖p j‖ ^ 2
  · apply (mul_le_mul_iff_left₀ hp).mp
    rw [← sq]
    exact (ht.trans (mul_le_mul_of_nonneg_left hm hz)).trans_eq (by ring)
  · exact (le_of_not_gt hp).trans (mul_nonneg hC hz)

theorem conjugate (h : SieveBound s t K C) :
    SieveBound s t (fun i j => conj (K i j)) C := by
  intro z
  have he (i : ι) :
      ‖∑ j ∈ t, z j * conj (K i j)‖ = ‖∑ j ∈ t, conj (z j) * K i j‖ := by
    rw [← Complex.norm_conj (∑ j ∈ t, conj (z j) * K i j)]
    simp only [map_sum, map_mul, Complex.conj_conj]
  simp only [he]
  simpa only [Complex.norm_conj] using h (fun j => conj (z j))

/-- The Hermitian adjoint inequality. -/
theorem adjoint (h : SieveBound s t K C) (hC : 0 ≤ C) :
    SieveBound t s (fun j i => conj (K i j)) C := (h.transpose hC).conjugate

end SieveBound
end
end PrimeVariance
