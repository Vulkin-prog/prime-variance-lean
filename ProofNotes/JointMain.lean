module

public import ProofNotes.JointAverage
public import PrimeResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional bounds for sparse sets and probability distributions -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Exceptions
@[expose] public section

open Mixed Vaughan Mixed.Exc Unweighted

variable {ε b : ℝ} {f : ℝ → ℂ}

theorem last_comparison (hf : BoundedVariationOn f (Set.Icc 0 2))
    (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℝ in atTop, ∀ {Q P δ : ℝ}, Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ P^2/(Q * X^b) ∧
        P^2/(Q * X^b) ≤ P^3/X^(1+δ+b) ∧ (P^3 ≤ X → E = ∅) ∧
        ∀ {q : ℕ} [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          joint f q X (Real.log (P*Q/X)) ε :=
  section_nine uniform_prime_twists hf he

theorem normalized_tail (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hb : 0 < b) (he : b < 2*ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, 0 < Q → Q ≤ X → 0 < P → P ≤ √X →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ P^2/(Q * X^b) ∧
        ∀ {q : ℕ} [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          joint f q X (Real.log (P*Q/X)-ε*Real.log X) 0 :=
  power_saving uniform_prime_twists hf hb he

theorem profile_bound (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hb : 0 < b) (he : b < 2*ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {B : ℝ}, 0 < B →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ B/X^b ∧
        ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X → q ∉ E →
          joint f q X (profile X B q-ε*Real.log X) 0 :=
  uniform_profile uniform_prime_twists hf hb he

theorem weighted_exceptions (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hb : 0 < b) (he : b < 2*ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ} {w : ℕ → ℝ}, supported S X →
      (∀ q ∈ S, 0 < w q) →
      ∑ q ∈ S with ¬ meets f X ε w q, w q ≤ 1/X^b :=
  weighted_profile uniform_prime_twists hf hb he

theorem subset_exceptions (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hb : 0 < b) (he : b < 2*ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ}, supported S X →
      ∃ E ⊆ S, (E.card:ℝ) ≤ S.card/X^b ∧
        ∀ {q : ℕ} [NeZero q], q ∈ S → q ∉ E →
          joint f q X (profile X S.card q-ε*Real.log X) 0 :=
  arbitrary_set uniform_prime_twists hf hb he

theorem probability_average (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ} {w : ℕ → ℝ}, supported S X →
      (∀ q ∈ S, 0 < w q) → (∑ q ∈ S, w q) = 1 →
      X * (expected X S w-ε*Real.log X) ≤ ∑ q ∈ S, w q * least X q :=
  average_minimum uniform_prime_twists he

theorem subset_average (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ}, supported S X →
      X * ((∑ q ∈ S, profile X S.card q) - S.card * (ε*Real.log X)) ≤ ∑ q ∈ S, least X q :=
  arbitrary_average uniform_prime_twists he

theorem power_subset (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ} {a r : ℝ}, X^r ≤ (S.card:ℝ) →
      (∀ q ∈ S, X^a ≤ (q:ℝ) ∧ (q:ℝ) ≤ X) →
      S.card * (X*Real.log X) * (min (a-1/2) ((3*a+r)/2-1)-ε) ≤ ∑ q ∈ S, least X q :=
  sparse_average uniform_prime_twists he

end
end PrimeVariance.Exceptions
