module

public import PrimeVariance.CoreLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Theorem 1.2 from the mixed moment and Proposition 2.2 -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open MeasureTheory
open scoped SchwartzMap

variable {X J L x Z U P₀ P δ ε : ℝ} {q : ℕ} {σ : Sign} {f : ℝ → ℂ} {Φ : 𝓢(ℝ, ℂ)}

theorem full_width (hq : 0 < q) (_hx : 0 < X) :
    width q X (Real.sqrt q) = Real.log ((q:ℝ)^(3/2:ℝ) / X) := by
  have he : (q:ℝ)^(3/2:ℝ) = Real.sqrt q * q := by
    rw [show (3:ℝ)/2 = 1/2+1 by norm_num,Real.rpow_add (by positivity),
      Real.rpow_one,Real.sqrt_eq_rpow]
  rw [width,he,div_div_eq_mul_div]

theorem width_formula (hq : 0 < q) (hx : 0 < X) :
    Real.log ((q:ℝ)^(3/2:ℝ) / X) = 3/2 * Real.log q - Real.log X := by
  rw [Real.log_div (by positivity) hx.ne',Real.log_rpow (by positivity)]

theorem full_admissible (hd : 0 < δ) (hx : 1 ≤ X) (hq : X^(2/3+δ) ≤ (q:ℝ))
    (hqX : (q : ℝ) ≤ X) : Admissible q X X (Real.sqrt q) δ := by
  have hx' := zero_lt_one.trans_le hx
  have hp : (0:ℝ) < q := lt_of_lt_of_le (by positivity) hq
  have hp' := Nat.cast_pos.mp hp
  refine ⟨hp',hqX,le_rfl,by positivity,?_,?_⟩
  · rw [Real.sq_sqrt hp.le,mul_comm]
  · have hl := Real.log_le_log (by positivity) hq
    rw [Real.log_rpow hx'] at hl
    rw [full_width hp' hx',width_formula hp' hx']
    linarith [mul_nonneg hd.le (Real.log_nonneg hx)]

/-- Theorem 1.2, with a threshold uniform in q and in both signs.
Values of f outside [0,2] are ignored in both the sum and the integral. -/
def ConductorLower (f : ℝ → ℂ) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ},
    X^(2/3 + δ) ≤ (q:ℝ) → (q:ℝ) ≤ X → q % 4 ≠ 2 → ∀ σ : Sign,
    X * (energyOn 2 f * Real.log ((q:ℝ)^(3/2:ℝ) / X) - ε * Real.log X) ≤
      mean q σ (fun χ => ‖primeSum f 0 X 2 χ‖^2)

theorem conductor_of_pairing (hf : BoundedVariationOn f (Set.Icc 0 2))
    (h : ∀ (Φ : 𝓢(ℝ, ℂ)), Cutoff Φ 2 → ∀ L : ℝ, 0 < L → MainPairing f Φ 2 L) :
    ConductorLower f := by
  intro δ ε hδ he
  obtain ⟨L,Φ,hL,hΦ,ha⟩ := conditional_lower (by norm_num) hf hδ he h
  filter_upwards [ha, cost_initial (δ := δ) hL hΦ,eventually_ge_atTop (1:ℝ)]
    with X h₁ h₂ hx q hq hqX h4 σ
  have hg := full_admissible hδ hx hq hqX
  rw [← full_width hg.pos hg.Xpos]
  exact h₁ (full_grid hx) hg h4 σ (h₂ hg h4 σ)

/-- Alternative proof using the centred prime estimate. -/
theorem UniformTwists.conductor (h : UniformTwists)
    (hf : BoundedVariationOn f (Set.Icc 0 2)) : ConductorLower f :=
  conductor_of_pairing hf fun _ hΦ _ hL => h.main (by norm_num) hf hΦ hL

end Mixed

end
end PrimeVariance
