module

public import ProofNotes.SharpFormula
public import Zeta23.ThmE.LocalCountChi
public import ProofNotes.SliceTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite height boxes for the zeros of primitive nonprincipal characters -/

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

/-- The box is closed at both end heights and includes its left edge. -/
def zeroBox [NeZero q] (χ : DC q) (β U : ℝ) : Set ℂ :=
  {ρ | IsNontrivialZeroL χ ρ ∧ β ≤ ρ.re ∧ |ρ.im| ≤ U}

theorem finite_box [NeZero q] (hq : 1 < q) (hχ : χ.IsPrimitive) (β U : ℝ) :
    (zeroBox χ β U).Finite := by
  refine ((LSeam_of hq hχ).finite_window (-U-1) U).subset ?_
  intro ρ h
  obtain ⟨hz,_,hy⟩ := h
  exact ⟨hz,by linarith [(abs_le.mp hy).1],(abs_le.mp hy).2⟩

/-- Count with multiplicity. There is no principal character term. -/
def countZeros (β U : ℝ) (χ : DC q) : ℝ :=
  if h : 1 < q ∧ χ.IsPrimitive then
    letI : NeZero q := ⟨by omega⟩
    ∑ ρ ∈ (finite_box h.1 h.2 β U).toFinset, (zeroMultL χ ρ : ℝ)
  else 0

theorem countZeros_eq [NeZero q] (hq : 1 < q) (hχ : χ.IsPrimitive) (β U : ℝ) :
    countZeros β U χ = ∑ ρ ∈ (finite_box hq hχ β U).toFinset, (zeroMultL χ ρ : ℝ) := by
  rw [countZeros,dite_eq_left (And.intro hq hχ)]

theorem countZeros_nn (χ : DC q) (β U : ℝ) : 0 ≤ countZeros β U χ := by
  unfold countZeros
  split
  · exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  · exact le_rfl

theorem countZeros_sub [NeZero q] (hq : 1 < q) (hχ : χ.IsPrimitive)
    (F : Finset (Root χ)) (h : ∀ ρ ∈ F, β ≤ (ρ:ℂ).re ∧ |(ρ:ℂ).im| ≤ U) :
    ∑ ρ ∈ F, (zeroMultL χ ρ : ℝ) ≤ countZeros β U χ := by
  rw [countZeros_eq hq hχ]
  have hs : F.map (Function.Embedding.subtype _) ⊆ (finite_box hq hχ β U).toFinset := by
    intro x hx
    obtain ⟨ρ,hρ,rfl⟩ := mem_map.mp hx
    rw [Set.Finite.mem_toFinset]
    exact ⟨ρ.property,h ρ hρ⟩
  have he := sum_le_sum_of_subset_of_nonneg (f := fun ρ => (zeroMultL χ ρ:ℝ))
    hs (fun _ _ _ => by positivity)
  rw [sum_map] at he
  exact he

theorem window_sub [NeZero q] (hq : 1 < q) (hχ : χ.IsPrimitive)
    (F : Finset ℂ) (h : ∀ ρ ∈ F, IsNontrivialZeroL χ ρ ∧ t < ρ.im ∧ ρ.im ≤ t+1) :
    ∑ ρ ∈ F, (zeroMultL χ ρ : ℝ) ≤ NcountL χ t (t+1) := by
  have hf : (zerosInL χ t (t+1)).Finite := (LSeam_of hq hχ).finite_window _ _
  have hs : F ⊆ hf.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset]
    exact h ρ hρ
  rw [NcountL,finsum_mem_eq_finite_toFinset_sum _ hf,Nat.cast_sum]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

/-- The primitive nonprincipal part of the density input in (9.1). -/
def GrandDensity : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
    ∀ {β M U : ℝ}, β ∈ Set.Icc (1/2:ℝ) 1 → 2 ≤ M → 2 ≤ U →
      ∑ m ∈ initial M, ∑ χ ∈ primitive m, countZeros β U χ ≤
        C*(M^2*U)^(ingham β + η)
end
end PrimeVariance.DensityProof
