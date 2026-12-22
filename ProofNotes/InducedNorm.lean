module

public import ProofNotes.InducedSigns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite transfer of all the fractional moments to the nonprincipal characters -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.AtOne
@[expose] public section

open Mixed Fractional Unweighted
variable {q d k n : ℕ} {σ : Sign} {X Y K H T R L C M D E b c a u v t y Z ρ η δ ε κ : ℝ}
variable {f : ℝ → ℂ}

open DirichletCharacter

/-- Division by φ(q)/2, with a zero for the principal character.
This makes the even and odd normalizations identical. -/
def partNorm (k q : ℕ) (σ : Sign) (F : DC q → ℂ) :=
  ((∑ χ ∈ part q σ, ‖F χ‖^exponent k)/halfMass q)^(1/exponent k)

theorem part_nonneg (k q : ℕ) [NeZero q] (σ : Sign) (F : DC q → ℂ) :
    0 ≤ partNorm k q σ F := by
  have hh := half_pos' q
  unfold partNorm
  positivity

theorem part_sum [NeZero q] {F : DC q → ℂ} (hk : 0 < k)
    (hu : 0 ≤ u) (h : u ≤ partNorm k q σ F) :
    halfMass q*u^exponent k ≤ ∑ χ ∈ part q σ, ‖F χ‖^exponent k := by
  have hp := zero_lt_one.trans_le (positive_exponent hk)
  have hh := half_pos' q
  have he := Real.rpow_le_rpow hu h hp.le
  rw [partNorm,one_div,Real.rpow_inv_rpow (by positivity) hp.ne'] at he
  rw [mul_comm,← le_div_iff₀ hh]
  exact he

theorem family_sum {F : DC q → ℂ} (hk : 0 < k) (hu : 0 ≤ u)
    (h : u ≤ normAt k q σ F) :
    ((family q σ).card:ℝ)*u^exponent k ≤ ∑ χ ∈ family q σ, ‖F χ‖^exponent k := by
  by_cases hm : 0 < (family q σ).card
  · have hp := zero_lt_one.trans_le (positive_exponent hk)
    have he := Real.rpow_le_rpow hu h hp.le
    rw [normAt,mean,one_div,Real.rpow_inv_rpow (by positivity) hp.ne'] at he
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact he
  simp [card_eq_zero.mp (Nat.eq_zero_of_not_pos hm)]

theorem norm_transfer [NeZero q] (hk : 0 < k) (h : Bounds X K) (hK : 2 < K)
    (hq : (q:ℝ) ≤ X) (hq' : 2 < q) (hT : 1 < q/T) (ht : K^3 ≤ T)
    (σ : Sign) (F : DC q → ℂ) (hu : 0 ≤ u)
    (he : ∀ d ∈ q.divisors, ∀ hd : d ∣ q, q/T ≤ d → d%4 ≠ 2 →
      u ≤ normAt k d σ (fun ψ => F (changeLevel hd ψ))) :
    (1-2/K)*u ≤ partNorm k q σ F := by
  have hp := positive_exponent hk
  have hp' := zero_lt_one.trans_le hp
  have ha := half_pos' q
  have hs := signed_transfer h hq hq' hT ht σ
    (show 0 ≤ u^exponent k by positivity) (fun χ => ‖F χ‖^exponent k)
    (fun _ => by positivity) (by
      intro d hd hd' hl h4
      exact family_sum hk hu (he d hd hd' hl h4))
  have h₀ : 0 < 1-2/K := sub_pos.mpr ((div_lt_one h.pos).mpr hK)
  have h₁ : 1-2/K ≤ 1 := sub_le_self _ (by have := h.pos; positivity)
  have hh : ((1-2/K)*u)^exponent k ≤ (1-2/K)*u^exponent k := by
    rw [Real.mul_rpow h₀.le hu]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_ge h₀ h₁ hp
  rw [mul_comm (halfMass _),← le_div_iff₀ ha] at hs
  have hl := Real.rpow_le_rpow (by positivity) (hh.trans hs)
    (show 0 ≤ 1/exponent k by positivity)
  rw [one_div,Real.rpow_rpow_inv (by positivity) hp'.ne'] at hl
  simpa only [partNorm,one_div] using hl

abbrev Sums := ℝ → (q : ℕ) → DC q → ℂ

/-- A common bound for lifting a character. A constant times √X is
enough here because the natural scale contains an extra √log X. -/
def portable (F : Sums) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ {q d : ℕ} [NeZero q], (q:ℝ) ≤ X →
    ∀ (hd : d ∣ q) (ψ : DC d), ‖F X d ψ - F X q (changeLevel hd ψ)‖ ≤ C*√X

def factor (k q : ℕ) (X E : ℝ) :=
  √(height k q X) / factorialRoot k * √E

def primitiveLower (k : ℕ) (F : Sums) (E : ℝ) :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ},
    (q:ℝ) ≤ X → q%4 ≠ 2 → δ ≤ height k q X → ∀ σ,
    √(X * Real.log X) * (factor k q X E - ε) ≤ normAt k q σ (F X q)

/-- Same normalizing factor as Theorem 12.1, with no excluded residue class. -/
def partLower (k : ℕ) (F : Sums) (E : ℝ) :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
    (q:ℝ) ≤ X → δ ≤ height k q X → ∀ σ,
    √(X * Real.log X) * (factor k q X E - ε) ≤ partNorm k q σ (F X q)

end
end PrimeVariance.AtOne
