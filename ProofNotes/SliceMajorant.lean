module

public import ProofNotes.SliceLevels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One endpoint-independent majorant for the sharp prime sums -/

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
open scoped ArithmeticFunction

def spectralCost (X ε β : ℝ) (χ : DC q) :=
  4*transformCost ε*X^(β+3*ε)*weightedZeros ε (leftEdge β) χ

def extra (X ε B β : ℝ) : ℝ := if β = 1/2 then B*X^(1/2+2*ε) else 0

def majorant (X ε B β : ℝ) (q : ℕ) (χ : DC q) :=
  if (q:ℝ) ≤ 4*X^2 then spectralCost X ε β χ + extra X ε B β else 0

theorem majorant_nn (hx : 0 < X) (he : 0 < ε) (hb : 0 ≤ B) (β : ℝ) (q : ℕ) (χ : DC q) :
    0 ≤ majorant X ε B β q χ := by
  have hh := transformCost_pos he
  have hi := weightedZeros_nn ε (leftEdge β) χ
  unfold majorant extra spectralCost
  split_ifs <;> positivity

theorem spectral_majorant [NeZero q] (hx : 1 ≤ X) (hj : 1 ≤ j) (hu : (j:ℝ) ≤ 2*X)
    (hq : 1 < q) (hχ : χ.IsPrimitive) (he : 0 < ε) (he' : ε ≤ 1) :
    ‖∑' ρ, prefixTerm X j χ ρ‖ ≤ ∑ β ∈ grid ε, spectralCost X ε β χ := by
  have hi (ρ : Root χ) : level ε (ρ:ℂ).re ∈ grid ε := level_hit he ρ.property.2.2.le
  have hh (F : Finset (Root χ)) :
      ‖∑ ρ ∈ F, prefixTerm X j χ ρ‖ ≤ ∑ β ∈ grid ε, spectralCost X ε β χ := by
    refine (norm_sum_le _ _).trans ?_
    rw [← sum_fiberwise_of_maps_to (fun ρ (_ : ρ ∈ F) => hi ρ)]
    exact sum_le_sum fun _ _ => one_level hx hj hu hq hχ he he' _
      (fun _ hr => (mem_filter.mp hr).2)
  exact le_of_tendsto ((sharp_formula hx hj hu hq hχ).1.hasSum.norm)
    (Eventually.of_forall hh)

def ArchBound (ε B : ℝ) : Prop :=
  ∀ {X : ℝ}, 1 ≤ X → ∀ {j : ℕ}, 1 ≤ j → (j:ℝ) ≤ 2*X →
    ∀ κ : ℕ, κ ≤ 1 → ∀ q : ℕ, ‖edgeIntegral κ q X j‖ ≤ B * X^(1/2+2*ε)

theorem majorize (hx : 1 ≤ X) (he : 0 < ε) (he' : ε ≤ 1)
    (hb : 0 ≤ B) (ha : ArchBound ε B) (hq : 1 < q) (hu : (q:ℝ) ≤ 4*X^2)
    (χ : DC q) (hχ : χ ∈ primitive q) (hj : (j:ℝ) ≤ 2*X) :
    ‖twist (Icc 1 j) Λ χ‖ ≤ ∑ β ∈ grid ε, majorant X ε B β q χ := by
  have hx' := zero_lt_one.trans_le hx
  by_cases hj' : 1 ≤ j
  · have : NeZero q := ⟨by omega⟩
    have hc : χ.IsPrimitive := (mem_primitive _).mp hχ
    have hz := spectral_majorant hx hj' hj hq hc he he'
    have hdk : parity χ ≤ 1 := by unfold parity; split <;> decide
    have hp := ha hx hj' hj _ hdk q
    have hh := (sharp_formula hx hj' hj hq hc).2
    have hm : twist (Icc 1 j) Λ χ = edgeIntegral (parity χ) q X j - ∑' ρ, prefixTerm X j χ ρ := by
      rw [hh]
      ring
    rw [hm]
    refine (norm_sub_le _ _).trans ((add_le_add hp hz).trans_eq ?_)
    simp only [majorant,ite_eq_left hu,sum_add_distrib,extra,sum_ite_eq',
      grid_first,ite_true,add_comm]
  · rw [twist,Icc_eq_empty_of_lt (by omega : j < 1),sum_empty,norm_zero]
    exact sum_nonneg fun β _ => majorant_nn hx' he hb β q χ
end
end PrimeVariance.DensityProof
