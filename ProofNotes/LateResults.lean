module

public import ProofNotes.LateMixtures
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous first moments with a longer list of weights -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open Endpoints Mixed Unweighted
variable {x : ℝ} {a₁ a₂ z : ℕ → ℂ} {g h : ℕ → ℝ} {S : Finset ℕ}

open AtOne MeasureTheory
variable {F : Finset (DC q)} {t₀ α β : ℝ} {f : ℝ → ℂ} {G : Finset (ℕ → ℝ)}

def squareResult (ρ C : ℝ) :=
  ∀ {f : ℝ → ℂ}, BoundedVariationOn f (Set.Icc 0 2) → 0 < energyOn 2 f →
      ∀ {a t c ε : ℝ}, a < limit^2 → 0 ≤ t → t < limit → c < fraction t → 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
        X/(Real.log X)^(1-ρ) ≤ (q:ℝ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ, ∀ {G},
        squareList G X δ → conclusions f X a t c C ε G (family q σ)

theorem square_result_of_endpoint (hr : 0 < ρ) (hC : 1 ≤ C) (h : atEndpoint ρ C) :
    squareResult ρ C := by
  intro f hf he a t c ε ha ht ht' hc hε
  obtain ⟨δ,hδ,hlst⟩ := ball_result_of_endpoint hr hC h hf he ha ht ht' hc hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hlst] with X hu q hq hl hs h4 σ G hG
  exact (hu hl hs h4 σ hG).1

/-- A fixed positive multiple of (log X)^2 weights is admissible.
The multiplier may depend on ρ, f and the margins. The first moment and
positive proportion constants have no dependence on f. -/
theorem square_result (hr : 0 < ρ) : ∃ C : ℝ, 1 ≤ C ∧ squareResult ρ C := by
  obtain ⟨C,hC,h⟩ := atEndpoint_exists hr
  exact ⟨C,hC,square_result_of_endpoint hr hC h⟩

theorem power_list (ha : α < 2) (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ {G}, admissibleList G X α → squareList G X δ := by
  filter_upwards [Real.tendsto_log_atTop.eventually
    ((tendsto_rpow_atTop (sub_pos.mpr ha)).eventually (eventually_ge_atTop (1/δ))),
    eventually_gt_atTop (1:ℝ)] with X hh hx G hG
  have hp := Real.log_pos hx
  refine ⟨hG.1.trans ?_,hG.2⟩
  rw [Real.rpow_sub hp,Real.rpow_two,div_le_div_iff₀ hd (by positivity)] at hh
  linarith

theorem powers_below_two (hr : 0 < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : ℝ → ℂ}, BoundedVariationOn f (Set.Icc 0 2) → 0 < energyOn 2 f →
      ∀ {α a t c ε : ℝ}, α < 2 → a < limit^2 → 0 ≤ t → t < limit → c < fraction t → 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
        X/(Real.log X)^(1-ρ) ≤ (q:ℝ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ, ∀ {G},
        admissibleList G X α → conclusions f X a t c C ε G (family q σ) := by
  obtain ⟨C,hC,h⟩ := square_result hr
  refine ⟨C,hC,?_⟩
  intro f hf he α a t c ε hα ha ht ht' hc hε
  obtain ⟨δ,hδ,hh⟩ := h hf he ha ht ht' hc hε
  filter_upwards [hh,power_list hα hδ] with X hu hv q hq hl hs h4 σ G hG
  exact hu hl hs h4 σ (hv hG)

end
end PrimeVariance.ConductorSieve
