module

public import ProofNotes.SharpArch
public import Zeta23.ThmE.MainChi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An absolutely convergent explicit formula for each sharp integer prefix -/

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
open scoped ArithmeticFunction
open Spectral

theorem sharp_arithmetic (hx : 1 ≤ X) (hj : 1 ≤ j) (hu : (j:ℝ) ≤ 2*X) (χ : DC q) (n : ℕ) :
    primePair χ (sharpTest X j) n =
      if n ∈ Icc 1 j then (Λ n : ℂ)*χ n else 0 := by
  by_cases hn : 2 ≤ n
  · have hh : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have h₀ : (0:ℝ) < n := by linarith
    have hp : (↑(√(n:ℝ)) : ℂ) ≠ 0 := by positivity
    rw [primePair,sharpTest,sharpTest,sharp_vanish (by linarith) hj
      (neg_nonpos.mpr (Real.log_nonneg hh)),sharp_sample hx hu hn,
      Real.exp_half,Real.exp_log h₀]
    by_cases h : n ≤ j
    · rw [ite_eq_left h,ite_eq_left (mem_Icc.mpr ⟨by omega,h⟩)]
      push_cast
      field_simp
      ring
    · simp [h]
  rcases (by omega : n = 0 ∨ n = 1) with rfl|rfl <;> simp [primePair]

theorem sharp_arithmetic_sum (hx : 1 ≤ X) (hj : 1 ≤ j) (hu : (j:ℝ) ≤ 2*X) (χ : DC q) :
    ∑' n : ℕ, primePair χ (sharpTest X j) n = twist (Icc 1 j) Λ χ := by
  rw [tsum_eq_sum (s := Icc 1 j)]
  · exact sum_congr rfl fun n hn => (sharp_arithmetic hx hj hu χ n).trans (ite_eq_left hn)
  · intro n hn
    rw [sharp_arithmetic hx hj hu,ite_eq_right hn]

variable [NeZero q] {χ : DC q}

abbrev Root (χ : DC q) := {ρ : ℂ // IsNontrivialZeroL χ ρ}

def prefixTerm (X : ℝ) (j : ℕ) (χ : DC q) (ρ : Root χ) : ℂ :=
  (zeroMultL χ ρ : ℂ) * vertical (sharpCut X j) ρ

/-- At every j, the smoothing takes place strictly between successive
integer samples. The zero sum counts the order of vanishing. -/
theorem sharp_formula (hx : 1 ≤ X) (hj : 1 ≤ j) (hu : (j:ℝ) ≤ 2*X) (hq : 1 < q)
    (hχ : χ.IsPrimitive) :
    Summable (prefixTerm X j χ) ∧
    ∑' ρ, prefixTerm X j χ ρ = -twist (Icc 1 j) Λ χ + edgeIntegral (parity χ) q X j := by
  have he := EF_lit_chi_L hq hχ (sharpTest X j) (sharpTest_smooth X j)
    (sharpTest_compact hx hj hu)
  simp_rw [sharp_transform] at he
  refine ⟨he.1,he.2.trans ?_⟩
  rw [literatureRHSchi,gamma_term_chi hq.le,← sharp_arithmetic_sum hx hj hu]
  rfl

theorem prefixTerm_bound (hx : 1 ≤ X) (hj : 1 ≤ j) (hu : (j:ℝ) ≤ 2*X)
    (he : 0 < ε) (he' : ε ≤ 1) (χ : DC q) (ρ : Root χ) :
    ‖prefixTerm X j χ ρ‖ ≤ (zeroMultL χ ρ : ℝ) *
      (4 * transformCost ε * X^((ρ:ℂ).re+2*ε) * decay ε (ρ:ℂ).im) := by
  rw [prefixTerm,norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left
    (vertical_decay hx hj hu he he' ρ.property.2.1.le ρ.property.2.2.le) (by positivity)
end
end PrimeVariance.DensityProof
