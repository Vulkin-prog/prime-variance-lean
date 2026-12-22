module

public import ProofNotes.CountingMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lower bounds for the counts of primes in reduced residue classes

For integer q between X^(2/3+δ) and X, use the actual cardinality in
each class. The lower bound has scale X/log X. The normalized character
sums satisfy the same bound at either primitive parity. -/

open Finset Filter ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Mixed Vaughan

variable {X δ ε : ℝ} {q : ℕ} {σ : Sign}

/-- Number of primes up to X in the given reduced class. -/
def count (q : ℕ) (X : ℝ) (a : (ZMod q)ˣ) : ℕ :=
  ((primes X).filter (fun p : ℕ => (p : ZMod q) = a.val)).card

/-- Only the primes prime to q enter the centre. -/
def centre (q : ℕ) (X : ℝ) : ℝ :=
  (((primes X).filter (fun p => p.Coprime q)).card:ℝ) / q.totient

/-- The variance is a sum, with no division by the number of classes. -/
def countVariance (q : ℕ) [NeZero q] (X : ℝ) : ℝ :=
  ∑ a : (ZMod q)ˣ, ((count q X a:ℝ) - centre q X)^2

theorem count_eq (q : ℕ) (X : ℝ) (a : (ZMod q)ˣ) :
    classMass q (primes X) ones a = (count q X a:ℝ) := by
  simp only [classMass,ones,count,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem centre_eq (q : ℕ) [NeZero q] (X : ℝ) :
    centre q X = (∑ a : (ZMod q)ˣ, (count q X a:ℝ)) / q.totient := by
  simp only [← count_eq,sum_classMass,unitMass,ones,centre,← sum_filter,sum_const,
    nsmul_eq_mul,mul_one]

theorem variance_eq_count (q : ℕ) [NeZero q] (X : ℝ) :
    variance q (primes X) ones = countVariance q X := by
  simp only [variance,varianceAt,unitMass,count_eq,countVariance,centre,ones,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one]

theorem variance_minimum (q : ℕ) [NeZero q] (X c : ℝ) :
    countVariance q X ≤ ∑ a : (ZMod q)ˣ, ((count q X a:ℝ) - c)^2 := by
  simpa only [variance_eq_count,varianceAt,count_eq] using
    variance_le_varianceAt q (primes X) ones c

/-- The prime-counting version of Theorem 1.1 at the empirical mean. -/
theorem individual_primes (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, ∀ [NeZero q],
      X^(2/3+δ) ≤ (q:ℝ) → (q:ℝ) ≤ X →
      X/Real.log X * (Real.log ((q:ℝ)^(3/2:ℝ)/X)/Real.log X - ε) ≤ countVariance q X := by
  filter_upwards [prime_variances hd he,eventually_ge_atTop (1:ℝ)] with X h hx q hq h₀ h₁
  have g := full_admissible hd hx h₀ h₁
  rw [← variance_eq_count,← full_width g.pos g.Xpos]
  exact (h g).2

/-- A stronger centre-free form, including X/(φ(q) log X). -/
theorem every_centre (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, ∀ [NeZero q],
      X^(2/3+δ) ≤ (q:ℝ) → (q:ℝ) ≤ X → ∀ c : ℝ,
      X/Real.log X * (Real.log ((q:ℝ)^(3/2:ℝ)/X)/Real.log X - ε) ≤
        ∑ a : (ZMod q)ˣ, ((count q X a:ℝ) - c)^2 := by
  filter_upwards [individual_primes hd he] with X h q hq h₀ h₁ c
  exact (h q h₀ h₁).trans (variance_minimum q X c)

/-- The corresponding statement for primes with logarithmic weights. -/
theorem individual_theta (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, ∀ [NeZero q],
      X^(2/3+δ) ≤ (q:ℝ) → (q:ℝ) ≤ X →
      X*(Real.log ((q:ℝ)^(3/2:ℝ)/X) - ε * Real.log X) ≤
        variance q (primes X) logWeight := by
  filter_upwards [prime_variances hd he,eventually_ge_atTop (1:ℝ)] with X h hx q hq h₀ h₁
  have g := full_admissible hd hx h₀ h₁
  rw [← full_width g.pos g.Xpos]
  exact (h g).1

/-- The prime-counting version of Theorem 1.2 for either parity. -/
theorem parity_primes (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ},
      X^(2/3+δ) ≤ (q:ℝ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ,
      X/Real.log X * (Real.log ((q:ℝ)^(3/2:ℝ)/X)/Real.log X - ε) ≤
        mean q σ (fun χ => ‖∑ p ∈ primes X, χ p‖^2) := by
  filter_upwards [prime_families hd he,eventually_ge_atTop (1:ℝ)] with X h hx q h₀ h₁ h4 σ
  have g := full_admissible hd hx h₀ h₁
  rw [← full_width g.pos g.Xpos]
  simpa only [twist,ones,Complex.ofReal_one,one_mul] using (h g h4 σ).2

theorem parity_theta (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ},
      X^(2/3+δ) ≤ (q:ℝ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ,
      X*(Real.log ((q:ℝ)^(3/2:ℝ)/X) - ε * Real.log X) ≤
        mean q σ (fun χ => ‖∑ p ∈ primes X, (Real.log p : ℂ) * χ p‖^2) := by
  filter_upwards [prime_families hd he,eventually_ge_atTop (1:ℝ)] with X h hx q h₀ h₁ h4 σ
  have g := full_admissible hd hx h₀ h₁
  rw [← full_width g.pos g.Xpos]
  exact (h g h4 σ).1

end
end PrimeVariance.Unweighted
