module

public import ProofNotes.IntervalForms
public import PrimeResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Supply the ordinary prime count already used in Theorem 1.5 -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.IntervalPair
@[expose] public section

variable {φ : ℝ → ℂ}

/-- The nonvanishing theorem in PrimeResults supplies the untwisted prime
count only. No estimate for a nonprincipal twist is required here. -/
theorem section_eleven (hf : BoundedVariationOn φ (Set.Icc 0 1)) :
    WideLower φ ∧ TopLower φ :=
  by_prime_count short_prime_count hf

end
end PrimeVariance.IntervalPair
