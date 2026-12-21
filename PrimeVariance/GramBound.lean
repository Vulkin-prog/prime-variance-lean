module

public import PrimeVariance.Character
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A second-moment estimate from the off-diagonal row sums -/

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace PrimeVariance
@[expose] public section

variable {ι : Type*} {q : ℕ}

theorem gram_self (F : Finset (DC q)) (x : (ZMod q)ˣ) :
    gram F x.val x.val = F.card := by
  simp [gram, Complex.conj_mul', DirichletCharacter.unit_norm_eq_one]

theorem gram_symm (F : Finset (DC q)) (x y : ZMod q) :
    ‖gram F x y‖ = ‖gram F y x‖ := by
  rw [← Complex.norm_conj (gram F x y)]
  simp only [gram, map_sum, map_mul, Complex.conj_conj, mul_comm]

theorem sum_offdiag_comm {R : Type*} [AddCommGroup R] (s : Finset ι) (f : ι → ι → R) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, f i j) = ∑ j ∈ s, ∑ i ∈ s.erase j, f i j := by
  rw [sum_congr (s₁ := s) rfl (fun i hi =>
    sum_erase_eq_sub (f := f i) hi)]
  rw [sum_sub_distrib, sum_comm, ← sum_sub_distrib]
  exact sum_congr rfl fun j hj => (sum_erase_eq_sub hj).symm

/-- Symmetric Schur bound on a finite set with diagonal removed. -/
theorem offdiag_le (s : Finset ι) (a : ι → ℝ) (g : ι → ι → ℝ) (hg : ∀ i j, 0 ≤ g i j)
    (hs : ∀ i j, g i j = g j i) (M : ℝ) (hM : ∀ i ∈ s, ∑ j ∈ s.erase i, g i j ≤ M) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, a i * a j * g i j) ≤ M * ∑ i ∈ s, a i ^ 2 := by
  have h1 : (∑ i ∈ s, ∑ j ∈ s.erase i, a i ^ 2 * g i j) ≤ M * ∑ i ∈ s, a i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM i hi) (sq_nonneg _)
  have h2 : (∑ i ∈ s, ∑ j ∈ s.erase i, a j ^ 2 * g i j) ≤ M * ∑ i ∈ s, a i ^ 2 := by
    rw [sum_offdiag_comm]
    exact le_of_eq_of_le (sum_congr rfl fun j _ =>
      sum_congr rfl fun i _ => by rw [hs i j]) h1
  have h3 : 2 * (∑ i ∈ s, ∑ j ∈ s.erase i, a i * a j * g i j) ≤
      (∑ i ∈ s, ∑ j ∈ s.erase i, a i ^ 2 * g i j) +
      (∑ i ∈ s, ∑ j ∈ s.erase i, a j ^ 2 * g i j) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith [mul_nonneg (sq_nonneg (a i - a j)) (hg i j)]
  linarith

theorem gram_offdiag (F : Finset (DC q)) (s : Finset ι) (x : ι → (ZMod q)ˣ) (c : ι → ℂ) :
    (((∑ χ ∈ F, ‖∑ i ∈ s, c i * χ (x i).val‖ ^ 2) -
      F.card * ∑ i ∈ s, ‖c i‖ ^ 2 : ℝ) : ℂ) =
    ∑ i ∈ s, ∑ j ∈ s.erase i, conj (c i) * c j * gram F (x i).val (x j).val := by
  rw [Complex.ofReal_sub, gram_energy F s (fun i => (x i).val) c,
    mul_sum, Complex.ofReal_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_erase_eq_sub hi, gram_self, Complex.conj_mul', Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_natCast, mul_comm (F.card : ℂ)]

/-- An absolute error estimate with arbitrary complex coefficients. -/
theorem gram_error_le (F : Finset (DC q)) (s : Finset ι) (x : ι → (ZMod q)ˣ)
    (c : ι → ℂ) (M : ℝ)
    (hM : ∀ i ∈ s, ∑ j ∈ s.erase i, ‖gram F (x i).val (x j).val‖ ≤ M) :
    |(∑ χ ∈ F, ‖∑ i ∈ s, c i * χ (x i).val‖ ^ 2) -
      F.card * ∑ i ∈ s, ‖c i‖ ^ 2| ≤ M * ∑ i ∈ s, ‖c i‖ ^ 2 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, gram_offdiag]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => norm_sum_le _ _).trans ?_)
  simp only [norm_mul, Complex.norm_conj]
  exact offdiag_le s (fun i => ‖c i‖) (fun i j => ‖gram F (x i).val (x j).val‖)
    (fun _ _ => norm_nonneg _) (fun _ _ => gram_symm _ _ _) M hM

end
end PrimeVariance
