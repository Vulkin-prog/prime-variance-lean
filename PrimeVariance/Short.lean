module

public import PrimeVariance.ShortVariance
public import PrimeVariance.ShortWidth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 1.5 and a wider range for interval variance -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

variable {f : ℝ → ℂ}

/-- The two conclusions of Theorem 1.5. The quantifiers for the threshold
are common to the class variance and both primitive parities. -/
def ShortLower (f : ℝ → ℂ) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ (Z : ℝ) (q : ℕ) [NeZero q],
    shortThreshold X Z * X^δ ≤ (q:ℝ) → (q:ℝ) ≤ Z → Z ≤ X →
    let M := Z*(energyOn 1 f * Real.log (q / shortThreshold X Z) - ε * Real.log X)
    M ≤ Dvariance q f X Z ∧ (q%4 ≠ 2 → ∀ σ, M ≤ mean q σ (fun χ => ‖D f X Z χ‖^2))

/-- A stronger bound. The origin may move with the modulus, the factor X^(3/5)
in the maximum is unnecessary and the logarithmic coefficient increases. -/
def ExtendedShort (f : ℝ → ℂ) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ (x Z : ℝ) (q : ℕ) [NeZero q],
    0 ≤ x → x + Z ≤ 2*X →
    cubeThreshold X Z * X^δ ≤ (q:ℝ) → (q:ℝ) ≤ Z → Z ≤ X →
    let M := Z*(energyOn 1 f * (3/2 * Real.log (q / cubeThreshold X Z)) - ε * Real.log X)
    M ≤ Dvariance q f x Z ∧ (q%4 ≠ 2 → ∀ σ, M ≤ mean q σ (fun χ => ‖D f x Z χ‖^2))

theorem MovingLower.extended (h : MovingLower f) : ExtendedShort f := by
  intro δ ε hd he
  filter_upwards [h δ ε hd he, eventually_ge_atTop (1:ℝ)] with X hh hx x Z q hq h0 h1 hl hz hu
  have ha := short_admissible hd hx (NeZero.pos q) hl hz hu
  have hz' : 1 ≤ Z := (show (1:ℝ) ≤ q by exact_mod_cast NeZero.pos q).trans hz
  have g : Grid x Z 1 (2*X) := ⟨h0,hz',by norm_num,by norm_num,by linarith,by linarith⟩
  have hm := hh g ha
  have heq : primeSum f x Z 1 (q := q) = D f x Z := funext fun _ => primeSum_one _ _ _ _
  rw [heq,short_width ha.Xpos ha.Zpos ha.pos, ← Dvariance_eq] at hm
  exact hm

theorem ExtendedShort.original (h : ExtendedShort f) : ShortLower f := by
  intro δ ε hd he
  filter_upwards [h δ ε hd he,eventually_ge_atTop (1:ℝ)] with X hh hx Z q hq hl hz hu
  have hz' := (Nat.cast_pos.mpr (NeZero.pos q)).trans_le hz
  obtain ⟨ha,hw⟩ := short_width_le hd hx hz' hl
  obtain ⟨hc,hp⟩ := hh X Z q (by linarith) (by linarith) ha hz hu
  have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right
    (mul_le_mul_of_nonneg_left hw (energyOn_nonneg 1 f)) (ε*Real.log X)) hz'.le
  exact ⟨hm.trans hc,fun h4 σ => hm.trans (hp h4 σ)⟩

theorem UniformTwists.extended (h : UniformTwists)
    (hf : BoundedVariationOn f (Set.Icc 0 1)) : ExtendedShort f :=
  (h.moving hf).extended

theorem UniformTwists.interval (h : UniformTwists)
    (hf : BoundedVariationOn f (Set.Icc 0 1)) : ShortLower f :=
  (h.extended hf).original


end Mixed

end
end PrimeVariance
