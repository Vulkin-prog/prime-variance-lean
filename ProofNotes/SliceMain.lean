module

public import ProofNotes.SliceLine
public import PrimeResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Close the density route with the nonvanishing proof -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.DensityProof
@[expose] public section

open Mixed Exc
open scoped SchwartzMap
variable {F₀ : ℝ → ℂ} {Φ : 𝓢(ℝ,ℂ)} {θ ν : ℝ}

/-- The arithmetic estimate over the zeros in (9.1), omitting the
principal character that is treated separately in the sieve. -/
theorem density_input : GrandDensity := by
  apply density_of_boundary
  intro q _ χ _ _ ρ hρ
  have hn : ρ ≠ 1 := by
    intro he
    have hh := hρ.2.2
    rw [he,Complex.one_re] at hh
    exact (lt_irrefl _ hh)
  exact le_of_not_gt fun h => New.grh q χ ρ h (Or.inr hn) hρ.1

/-- Composition of the grand density input, the sharp explicit formula
and the exceptional-set estimate. -/
theorem by_density (hf : BoundedVariationOn F₀ (Set.Icc 0 2))
    (hΦ : Cutoff Φ 2) (ht : 0 < θ) (hn : 0 < ν) :
    0 < loss θ ν ∧
    ∀ᶠ X : ℝ in atTop, ∀ {δ Q P v τ : ℝ}, θ ≤ δ → Exc.Scales X Q P δ →
      1/3 ≤ v → v ≤ 2/5 → P ≤ X^v → TauEq v τ →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b (X/Q * X^θ) P ((Real.log X)^3) →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ X^(exponent v τ + ν) ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → ∀ σ,
          ‖(∑ χ ∈ family q σ, primeSum F₀ 0 X 2 χ * conj (test I b Φ X χ)) / q -
            (((family q σ).card : ℂ) / q) * diagonal F₀ 0 X 2 I b Φ‖ ≤ X ^ (1-loss θ ν) := by
  exact density_route density_input hf hΦ ht hn

end
end PrimeVariance.DensityProof
