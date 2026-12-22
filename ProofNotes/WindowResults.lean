module

public import ProofNotes.WindowVariants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The endpoint formulas for classes, prime counts and primitive families -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.Endpoints
@[expose] public section

open Pairs Unweighted Mixed BandOverlap

variable {x X Y Z C A D ε δ : ℝ} {S T : Finset ℕ} {d h n m p q : ℕ}
variable {g : ℕ → ℕ} {w : ℕ → ℝ} {c : ℕ → ℂ}

variable {f : ℝ → ℂ} {ρ γ β : ℝ}

/-- The factor 2^ω(q) is needed here only for the primitive means.
Every modulus in the logarithmic range qualifies for the class estimates. -/
def top (f : ℝ → ℂ) (x Z ρ ε : ℝ) :=
  ∀ q : ℕ, ∀ [NeZero q], Z/(Real.log Z)^(1-ρ) ≤ (q:ℝ) → (q:ℝ) ≤ Z →
    let P := Z*multiplicity q ≤ q*(Real.log Z)^(1-ρ)
    paper f x Z ε q P ∧ statistics x Z ε q P

/-- The list of excluded moduli can be fixed independently of the
starting point x, the tolerance, the function and the parity. -/
def almost (f : ℝ → ℂ) (x Z γ β ε : ℝ) :=
  ∀ q : ℕ, ∀ [NeZero q], Z/(Real.log Z)^γ ≤ (q:ℝ) → (q:ℝ) ≤ Z →
    paper f x Z ε q (q ∉ exceptional Z β) ∧ statistics x Z ε q (q ∉ exceptional Z β)

theorem initial_top (hf : BoundedVariationOn f (Set.Icc 0 1)) (hd : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, top f 0 X ρ ε := by
  filter_upwards [first_asymptotic hf hd he,first_asymptotic one_bv hd he,
    eventually_ge_atTop (2:ℝ)] with X ht ho hx q hq hl hu
  have t : Window 0 X := ⟨le_rfl,hx,by nlinarith⟩
  exact ⟨paper_agrees t ht q hl hu,statistics_agree t ho q hl hu⟩

theorem initial_typical (hf : BoundedVariationOn f (Set.Icc 0 1))
    (hb : Real.log 2 < β) (hg : β+γ < 1) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, almost f 0 X γ β ε := by
  filter_upwards [initial_outside hf hb hg he,initial_outside one_bv hb hg he,
    eventually_ge_atTop (2:ℝ)] with X ht ho hx q hq hl hu
  have t : Window 0 X := ⟨le_rfl,hx,by nlinarith⟩
  exact ⟨paper_off t ht q hl hu,statistics_off t ho q hl hu⟩

theorem original_top (h : Height.ShortPNT) (hf : BoundedVariationOn f (Set.Icc 0 1))
    (hd : 0 < δ) (hr : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {Z : ℝ}, X^(3/5+δ) ≤ Z → Z ≤ X → top f X Z ρ ε := by
  filter_upwards [interval_asymptotic h hf hd hr he,interval_asymptotic h one_bv hd hr he,
    eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop
      (by positivity : 0 < 3/5+δ)).eventually (eventually_ge_atTop 2)]
    with X ht ho hx hk Z hl hu q hq hl' hu'
  have hz := (Real.rpow_le_rpow_of_exponent_le hx (by linarith : (1:ℝ)/2 ≤ 3/5+δ)).trans hl
  have t := make_window (hk.trans hl) hz (zero_le_one.trans hx) (by linarith)
  exact ⟨paper_agrees t (ht hl hu) q hl' hu',statistics_agree t (ho hl hu) q hl' hu'⟩

theorem moving_top (h : squareRootMass) (hf : BoundedVariationOn f (Set.Icc 0 1))
    (hd : 0 < δ) (hr : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {x Z : ℝ}, 0 ≤ x → x+Z ≤ 2*X →
      X^(1/2+δ) ≤ Z → top f x Z ρ ε := by
  filter_upwards [moving_asymptotic h hf hd hr he,moving_asymptotic h one_bv hd hr he,
    eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop
      (by positivity : 0 < 1/2+δ)).eventually (eventually_ge_atTop 2)]
    with X ht ho hx hk x Z ha hu hl q hq hl' hu'
  have hz := (Real.rpow_le_rpow_of_exponent_le hx (by linarith : (1:ℝ)/2 ≤ 1/2+δ)).trans hl
  have t := make_window (hk.trans hl) hz ha hu
  exact ⟨paper_agrees t (ht ha hu hl) q hl' hu',statistics_agree t (ho ha hu hl) q hl' hu'⟩

theorem moving_typical (h : squareRootMass) (hf : BoundedVariationOn f (Set.Icc 0 1))
    (hd : 0 < δ) (hb : Real.log 2 < β) (hg : β+γ < 1) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {x Z : ℝ}, 0 ≤ x → x+Z ≤ 2*X →
      X^(1/2+δ) ≤ Z → almost f x Z γ β ε := by
  filter_upwards [translated_outside h hf hd hb hg he,translated_outside h one_bv hd hb hg he,
    eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop
      (by positivity : 0 < 1/2+δ)).eventually (eventually_ge_atTop 2)]
    with X ht ho hx hk x Z ha hu hl q hq hl' hu'
  have hz := (Real.rpow_le_rpow_of_exponent_le hx (by linarith : (1:ℝ)/2 ≤ 1/2+δ)).trans hl
  have t := make_window (hk.trans hl) hz ha hu
  exact ⟨paper_off t (ht ha hu hl) q hl' hu',statistics_off t (ho ha hu hl) q hl' hu'⟩

end
end PrimeVariance.Endpoints
