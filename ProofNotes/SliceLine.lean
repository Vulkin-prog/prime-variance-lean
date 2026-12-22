module

public import ProofNotes.SliceInput
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Isolating the last nonvanishing input in the density route -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.DensityProof
@[expose] public section

open MeasureTheory Mixed
variable {X Y Z K T A B D M R L a b t x y u v τ β η δ ε θ ν : ℝ}
variable {s : ℂ} {g : ℝ → ℝ} {f : ℝ → ℂ}
variable {i j k l m n q : ℕ}
open Zeta23 Zeta23.ThmE
variable {κ : ℕ} {C : ℝ}
variable {U : ℝ} {χ : DC q}

/-- Only zeros of primitive nonprincipal characters in the open
critical strip occur in the deduction. -/
def RightBoundary : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DC q), 1 < q → χ.IsPrimitive →
    ∀ ρ, IsNontrivialZeroL χ ρ → ρ.re ≤ 1/2

theorem beyond_line (h : RightBoundary) (hb : 1/2 < β) (χ : DC q) (U : ℝ) :
    countZeros β U χ = 0 := by
  by_cases hh : 1 < q ∧ χ.IsPrimitive
  · have : NeZero q := ⟨by omega⟩
    rw [countZeros_eq hh.1 hh.2]
    refine sum_eq_zero fun ρ hρ => ?_
    rw [Set.Finite.mem_toFinset] at hρ
    exact False.elim (hb.not_ge (hρ.2.1.trans (h q χ hh.1 hh.2 ρ hρ.1)))
  · rw [countZeros,dite_eq_right hh]

theorem on_line_count (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {M U : ℝ}, 2 ≤ M → 2 ≤ U →
      ∑ m ∈ initial M, ∑ χ ∈ primitive m, countZeros (1/2) U χ ≤ B*(M^2*U)^(1+ε) := by
  obtain ⟨B,hB,h⟩ := individual_boxes he
  refine ⟨B,hB,?_⟩
  intro M U hm hu
  have hm' : 0 < M := by linarith
  have hu' : 0 < U := by linarith
  have hs : M^ε ≤ (M^2)^ε :=
    Real.rpow_le_rpow hm'.le (le_self_pow₀ (by linarith) (by decide)) he.le
  let C := B * (M^2)^ε * U^(1+ε)
  have hc : 0 ≤ C := by unfold C; positivity
  have heq : B*(M^2*U)^(1+ε) = C*M^2 := by
    unfold C
    rw [Real.mul_rpow (sq_nonneg _) hu'.le,Real.rpow_add (by positivity : 0 < M^2),Real.rpow_one]
    ring
  rw [heq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (primitive_total hm'.le) hc)
  rw [mul_sum]
  refine sum_le_sum fun m h₁ => ?_
  have h₂ := (Real.rpow_le_rpow (Nat.cast_nonneg _) (within_initial _ _ h₁).2 he.le).trans hs
  refine (sum_le_card_nsmul _ _ C (fun χ _ => (h χ (1/2) hu).trans ?_)).trans_eq
    (by rw [nsmul_eq_mul,mul_comm])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hB) (by positivity)

/-- This separate proof of the input uses the half-plane result.
The reduction density_route has no such dependency. -/
theorem density_of_boundary (h : RightBoundary) : GrandDensity := by
  intro η he
  obtain ⟨B,hB,hc⟩ := on_line_count he
  refine ⟨B,hB,?_⟩
  intro β M U hb hm hu
  rcases hb.1.eq_or_lt with heq|hβ
  · rw [← heq,show ingham (1/2) = 1 by norm_num [ingham]]
    exact hc hm hu
  · simp only [beyond_line h hβ,sum_const_zero]
    have hu' : 0 < U := by linarith
    positivity
end
end PrimeVariance.DensityProof
