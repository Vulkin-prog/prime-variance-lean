module

public import PrimeVariance.Pairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mixed moment over primitive characters of either parity -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open scoped SchwartzMap

theorem log_cube {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, (Real.log X)^3 ≤ X^δ := by
  filter_upwards [bounds_range (by positivity : 0 < δ/3)] with X h
  apply (pow_le_pow_left₀ (Real.log_nonneg h.scale) h.log 3).trans_eq
  rw [← Real.rpow_mul_natCast h.Xpos.le,show δ/3 * (↑(3 : ℕ) : ℝ) = δ by norm_num]

theorem full_grid {X : ℝ} (hx : 1 ≤ X) : Grid 0 X 2 (2*X) :=
  ⟨le_rfl,hx,by norm_num,le_rfl,by rw [zero_add],by linarith⟩

theorem normalize {s t : ℂ} {n q : ℕ} (hq : 0 < q) {B : ℝ}
    (h : ‖s - n*t‖ ≤ q*B) :
    ‖s / q - ((n : ℂ) / q) * t‖ ≤ B := by
  rw [div_mul_eq_mul_div,← sub_div,norm_div, Complex.norm_natCast,div_le_iff₀ (by positivity)]
  exact h.trans_eq (mul_comm _ _)

/-- The normalized estimate of §2, allowing an arbitrary loss ε in the power. -/
def FullMixed (f : ℝ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (L ε : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q : ℝ) ≤ X →
    ∀ {P₀ P : ℝ}, X/q * X^L ≤ P₀ → P₀ ≤ P → P ≤ Real.sqrt q * X^(-L) →
    ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P ((Real.log X)^3) → ∀ σ : Sign,
    ‖(∑ χ ∈ family q σ, primeSum f 0 X 2 χ * conj (test I b Φ X χ)) / q -
      (((family q σ).card : ℂ) / q) * diagonal f 0 X 2 I b Φ‖ ≤ X ^ (1-L+ε)

theorem UniformTwists.full (h : UniformTwists) {f : ℝ → ℂ} {Φ : 𝓢(ℝ, ℂ)}
    (hf : BoundedVariationOn f (Set.Icc 0 2)) (hΦ : Cutoff Φ 2)
    {L ε : ℝ} (hl : 0 < L) (he : 0 < ε) : FullMixed f Φ L ε := by
  filter_upwards [h.pairing hf hΦ he, eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hl).eventually (eventually_ge_atTop 6),
    log_cube (show 0 < ε/15 by positivity)] with X hh hx h₁ h₂ q hq hqX P₀ P hlo hpp hhi I b hI σ
  have hx' := zero_lt_one.trans_le hx
  rw [Real.rpow_neg hx'.le,← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hhi
  have hg := gap_full hq hqX h₁ hlo hpp hhi
  have ht := hh (full_grid hx) hg (hI.mono h₂) σ
  simp only [testSum_zero] at ht
  apply normalize hq
  refine ht.trans_eq ?_
  rw [show 1-L+ε = 1+(ε-L) by ring,Real.rpow_add hx',Real.rpow_one,Real.rpow_sub hx']
  ring

/-- The assertion for the translated band before normalization by the family size. -/
def ShortMixed (f : ℝ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (L ε : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → ∀ {Z : ℝ}, (q : ℝ) ≤ Z → Z ≤ X →
    ∀ {P₀ P : ℝ}, Z/q * X^L ≤ P₀ → P₀ ≤ P → X*(P*X^L)^2 ≤ q*Z →
    ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P ((Real.log X)^3) → ∀ σ : Sign,
    ‖(∑ χ ∈ family q σ, D f X Z χ * conj (testSum I b Φ X Z χ)) -
      (family q σ).card * diagonal f X Z 1 I b Φ‖ ≤ q * Z * X ^ (-L+ε)

theorem UniformTwists.short (h : UniformTwists) {f : ℝ → ℂ} {Φ : 𝓢(ℝ, ℂ)}
    (hf : BoundedVariationOn f (Set.Icc 0 1)) (hΦ : Cutoff Φ 1)
    {L ε : ℝ} (hl : 0 < L) (he : 0 < ε) : ShortMixed f Φ L ε := by
  filter_upwards [h.pairing hf hΦ he,
    (tendsto_rpow_atTop hl).eventually (eventually_ge_atTop 6),
    log_cube (show 0 < ε/15 by positivity)] with X hh h₁ h₂ q hq Z hqZ hz P₀ P hlo hpp hhi I b hI σ
  have hg : Gap q X Z (X^L) P₀ P := ⟨hq,hqZ,hz,h₁,hlo,hpp,hhi⟩
  have ht := hh (short_grid ((show (1 : ℝ) ≤ q by exact_mod_cast hq).trans hqZ) hz)
    hg (hI.mono h₂) σ
  rw [show -L+ε = ε-L by ring,Real.rpow_sub hg.Xpos]
  simpa only [D,primeSum,one_mul] using ht

end Mixed

end
end PrimeVariance
