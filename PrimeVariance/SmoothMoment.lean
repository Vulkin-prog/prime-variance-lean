module

public import PrimeVariance.Poisson
public import PrimeVariance.Samples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mean squares with a smooth factor whose length depends on the character -/

open Finset Filter
open scoped SchwartzMap FourierTransform ComplexConjugate Topology
noncomputable section
namespace PrimeVariance
namespace Paired
@[expose] public section

variable {κ : Type*} {F : Finset κ} {D N δ B X R : ℝ} {s : Finset ℕ}

theorem positive_moment_of_step {W : 𝓢(ℝ, ℂ)} {C : ℝ} (h : StepBound W C) :
    ∀ {κ : Type*} {F : Finset κ} {D N δ B X R : ℝ} {s : Finset ℕ}
      {ω : κ → ℕ → ℂ}, PolynomialSieve F ω D → (∀ u ∈ F, ∀ n, ‖ω u n‖ ≤ 1) →
      1 ≤ N → Within s N → ∀ z : ℕ → ℂ, 0 < δ → δ ≤ 1 → 1 ≤ B →
      (∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ B * (n : ℝ) ^ δ) →
      0 < R → N * R ≤ X → ∀ H : κ → ℝ, (∀ u ∈ F, R ≤ H u ∧ H u ≤ 2 * R) →
      ∑ u ∈ F, ‖poly s z (ω u) * positive W (H u) (ω u)‖ ^ 2 ≤
        C^2 * ((28 * (N * R) + 16 * D) * (B * X ^ δ * (mass s z * R))) := by
  intro κ F D N δ B X R s ω hS hω hN hs z hδ hδ' hB hd hR hX H hH
  let f (n : ℕ) (u : κ) :=
    ∑ j ∈ range n, step W (H u) j * (poly s z (ω u) * partialSum (ω u) j)
  have ht (u : κ) (hu : u ∈ F) : Tendsto (fun n => f n u) atTop
      (𝓝 (poly s z (ω u) * positive W (H u) (ω u))) := by
    have hh := (tendsto_abel W (hR.trans_le (hH u hu).1) (hω u hu)).const_mul (poly s z (ω u))
    convert! hh using 1
    ext n
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have ht' := tendsto_finsetSum F (fun u hu => (ht u hu).norm.pow 2)
  apply le_of_tendsto ht'
  exact Eventually.of_forall fun n => finite_abel hS hN hs z hδ hδ' hB hd hR hX
    (fun u => step W (H u)) (fun u hu => h hR (hH u hu).1 (hH u hu).2) n

theorem positive_moment (W : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Type*} {F : Finset κ} {D N δ B X R : ℝ} {s : Finset ℕ}
      {ω : κ → ℕ → ℂ}, PolynomialSieve F ω D → (∀ u ∈ F, ∀ n, ‖ω u n‖ ≤ 1) →
      1 ≤ N → Within s N → ∀ z : ℕ → ℂ, 0 < δ → δ ≤ 1 → 1 ≤ B →
      (∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ B * (n : ℝ) ^ δ) →
      0 < R → N * R ≤ X → ∀ H : κ → ℝ, (∀ u ∈ F, R ≤ H u ∧ H u ≤ 2 * R) →
      ∑ u ∈ F, ‖poly s z (ω u) * positive W (H u) (ω u)‖ ^ 2 ≤
        C * ((28 * (N * R) + 16 * D) * (B * X ^ δ * (mass s z * R))) := by
  obtain ⟨C,hC,h⟩ := step_bound W
  exact ⟨C ^ 2, by positivity, positive_moment_of_step h⟩

theorem twisted_split_sign {q : ℕ} (W : 𝓢(ℝ, ℂ)) {H : ℝ} (hH : 0 < H)
    (χ : DC q) (hq : q ≠ 1) :
    Smooth.twisted W H χ =
      positive W H (fun n => χ n) +
      χ (-1) * positive (Smooth.reflect W) H (fun n => χ n) := by
  let f (n : ℤ) := χ n * W (n / H)
  have h := Smooth.summable_character W hH.ne' χ
  have h₁ : Summable (fun n : ℕ => f n) := h.comp_injective Nat.cast_injective
  have h₂ : Summable (fun n : ℕ => f (-(n + 1 : ℤ))) :=
    h.comp_injective (show Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) by
      intro i j he; dsimp only at he; omega)
  change ∑' n, f n = _
  rw [tsum_of_nat_of_neg_add_one h₁ h₂, h₁.tsum_eq_zero_add, Nat.cast_zero,
    show f 0 = 0 by simp [f, χ.map_zero' hq], zero_add, positive, positive, ← tsum_mul_left]
  congr 1
  · exact tsum_congr fun j => by simp [f, sample]
  · refine tsum_congr fun j => ?_
    simp only [f, Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast, neg_div, sample,
      Nat.cast_add, Nat.cast_one, Smooth.reflect_apply]
    rw [← neg_one_mul ((j : ZMod q) + 1), map_mul, mul_assoc]

theorem norm_sq_split (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) _).trans
    (by nlinarith [sq_nonneg (‖x‖ - ‖y‖)])

structure TwoSteps (W : 𝓢(ℝ, ℂ)) (A : ℝ) : Prop where
  pos : StepBound W A
  neg : StepBound (Smooth.reflect W) A

theorem TwoSteps.mono {W : 𝓢(ℝ, ℂ)} {A B : ℝ}
    (h : TwoSteps W A) (he : A ≤ B) : TwoSteps W B :=
  ⟨StepBound.mono h.pos he,StepBound.mono h.neg he⟩

theorem two_steps (W : 𝓢(ℝ, ℂ)) : ∃ A : ℝ, 0 < A ∧ TwoSteps W A := by
  obtain ⟨A,ha,h₁⟩ := step_bound W
  obtain ⟨B,hb,h₂⟩ := step_bound (Smooth.reflect W)
  exact ⟨A+B,by positivity,StepBound.mono h₁ (by linarith),StepBound.mono h₂ (by linarith)⟩

theorem variable_of_steps {W : 𝓢(ℝ, ℂ)} {A : ℝ} (hc : TwoSteps W A) :
    ∀ {κ : Type*} {F : Finset κ} {D N δ B X R : ℝ} {s : Finset ℕ}
      {q : κ → ℕ} (χ : ∀ u, DC (q u)),
      PolynomialSieve F (fun u n => χ u n) D → (∀ u ∈ F, q u ≠ 1) →
      1 ≤ N → Within s N → ∀ z : ℕ → ℂ, 0 < δ → δ ≤ 1 → 1 ≤ B →
      (∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ B * (n : ℝ) ^ δ) →
      0 < R → N * R ≤ X → ∀ H : κ → ℝ, (∀ u ∈ F, R ≤ H u ∧ H u ≤ 2 * R) →
      ∑ u ∈ F, ‖poly s z (fun n => χ u n) * Smooth.twisted W (H u) (χ u)‖ ^ 2 ≤
        (2*A^2+2*A^2) * ((28 * (N * R) + 16 * D) * (B * X ^ δ * (mass s z * R))) := by
  intro κ F D N δ B X R s q χ hS hq hN hs z hδ hδ' hB hd hR hX H hH
  let ω (u : κ) (n : ℕ) := χ u n
  have hω : ∀ u ∈ F, ∀ n, ‖ω u n‖ ≤ 1 := fun u _ n => (χ u).norm_le_one _
  have hp := positive_moment_of_step hc.pos hS hω hN hs z hδ hδ' hB hd hR hX H hH
  have hm := positive_moment_of_step hc.neg hS hω hN hs z hδ hδ' hB hd hR hX H hH
  calc
    _ ≤ ∑ u ∈ F, (2 * ‖poly s z (ω u) * positive W (H u) (ω u)‖ ^ 2 +
                  2 * ‖poly s z (ω u) * positive (Smooth.reflect W) (H u) (ω u)‖ ^ 2) := by
      refine sum_le_sum fun u hu => ?_
      rw [twisted_split_sign W (hR.trans_le (hH u hu).1) _ (hq u hu), mul_add]
      refine (norm_sq_split _ _).trans_eq ?_
      simp only [ω, norm_mul, DirichletCharacter.norm_neg_one, one_mul]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_mul, mul_assoc 2 (A^2)]
      exact add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num))
        (mul_le_mul_of_nonneg_left hm (by norm_num))

/-- Arbitrary moduli and characters, with a large-sieve inequality stated explicitly.
The scales in the rows may differ by a factor of two. -/
theorem variable_moment (W : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Type*} {F : Finset κ} {D N δ B X R : ℝ} {s : Finset ℕ}
      {q : κ → ℕ} (χ : ∀ u, DC (q u)),
      PolynomialSieve F (fun u n => χ u n) D → (∀ u ∈ F, q u ≠ 1) →
      1 ≤ N → Within s N → ∀ z : ℕ → ℂ, 0 < δ → δ ≤ 1 → 1 ≤ B →
      (∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ B * (n : ℝ) ^ δ) →
      0 < R → N * R ≤ X → ∀ H : κ → ℝ, (∀ u ∈ F, R ≤ H u ∧ H u ≤ 2 * R) →
      ∑ u ∈ F, ‖poly s z (fun n => χ u n) * Smooth.twisted W (H u) (χ u)‖ ^ 2 ≤
        C * ((28 * (N * R) + 16 * D) * (B * X ^ δ * (mass s z * R))) := by
  obtain ⟨A,ha,h⟩ := two_steps W
  exact ⟨2*A^2+2*A^2,by positivity,variable_of_steps h⟩

end
end Paired
end PrimeVariance
