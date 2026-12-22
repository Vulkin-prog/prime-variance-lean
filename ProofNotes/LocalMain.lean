module

public import ProofNotes.LocalVariance
public import ProofNotes.CountTwists
public import PrimeResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unconditional bounds for moving intervals and exceptional sets

Only the final composition in this file imports the proof of half-plane
nonvanishing. LocalVariance states the precise twisted-sum input. -/

open Finset Filter ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Mixed Vaughan

open Mixed.Exc
variable {δ ε η c ν : ℝ}

theorem moving_intervals (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (x Z : ℝ) (q : ℕ) [NeZero q], 0 ≤ x → x+Z ≤ 2*X →
      cubeThreshold X Z * X^δ ≤ (q:ℝ) → (q:ℝ) ≤ Z → Z ≤ X →
      interval_bounds q x Z (Z * (3/2 * Real.log (q / cubeThreshold X Z) - ε * Real.log X)) :=
  translated_prime_bounds uniform_prime_twists hd he

theorem counts_ending_at (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ (Z : ℝ) (q : ℕ) [NeZero q],
      cubeThreshold Y Z * Y^δ ≤ (q:ℝ) → (q:ℝ) ≤ Z → Z ≤ Y →
      let N := Z/Real.log Y * (3/2 * Real.log (q / cubeThreshold Y Z) / Real.log Y - ε)
      (∀ c : ℝ, N ≤ ∑ a : (ZMod q)ˣ, ((localCount q (Y-Z) Z a : ℝ) - c)^2) ∧
      (q%4 ≠ 2 → ∀ σ, N ≤ mean q σ (fun χ => ‖∑ p ∈ localPrimes (Y-Z) Z, χ p‖^2)) :=
  ending_at uniform_prime_twists hd he

theorem exceptional_counts (hd : 0 < δ) (he : 0 < ε) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, Count E X Q P ν ∧
        ∀ {q : ℕ} [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          triple q X (Real.log (P*Q/X)-ε*Real.log X) :=
  twisted_three uniform_prime_twists hd he hn

theorem prescribed_counts (hh : 0 ≤ η) (hc : 0 < c) (hs : η+c < 1/6) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ) ≤ X^(3*η+2*c+ν) ∧
      ∀ {q : ℕ} [NeZero q], X^(2/3-η) ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
        c * X / Real.log X ≤ countVariance q X ∧ triple q X (c*Real.log X) :=
  twisted_prescribed uniform_prime_twists hh hc hs hn

theorem near_counts {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ) ≤ X^ξ ∧
      ∀ {q : ℕ} [NeZero q], X^(2/3-η) ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
        c * X / Real.log X ≤ countVariance q X ∧ triple q X (c*Real.log X) :=
  twisted_near uniform_prime_twists hξ

end
end PrimeVariance.Unweighted
