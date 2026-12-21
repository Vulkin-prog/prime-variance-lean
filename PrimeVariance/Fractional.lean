module

public import PrimeVariance.FractionalScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The fractional moment lower bound at one modulus -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Fractional

open Mixed
open scoped Real Topology
variable {ι : Type*} {k q n : ℕ} {σ : Sign} {X Y H J P P₀ L C U Z K α δ ε η ρ a b c x y r : ℝ}
variable {f : ℝ → ℂ} {w W Φ : 𝓢(ℝ, ℂ)} {s t : Finset ℕ}
variable {ζ : ℝ}

/-- The uniform little-oh in Theorem 12.1. -/
def Lower (k : ℕ) (f : ℝ → ℂ) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ},
    (q:ℝ) ≤ X → q % 4 ≠ 2 → δ ≤ height k q X → ∀ σ : Sign,
    √(X * Real.log X) * (√(height k q X) / factorialRoot k * √(energyOn 2 f) - ε) ≤
      primeNorm k q σ X f

theorem lower_squared (h : UniformTwists) (hk : 2 ≤ k)
    (hf : BoundedVariationOn f (Set.Icc 0 2)) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, (q:ℝ) ≤ X → q % 4 ≠ 2 → δ ≤ height k q X →
      ∀ σ : Sign, X*Real.log X*(height k q X*energyOn 2 f-ε) ≤
      (factorialRoot k * primeNorm k q σ X f)^2 := by
  let F := energyOn 2 f
  have hF : 0 ≤ F := energyOn_nonneg _ _
  let ζ := min (δ/2) (ε/(2*(1+F)))
  have hz : 0 < ζ := by unfold ζ; positivity
  have hz' : ζ ≤ δ/2 := min_le_left _ _
  have hz'' : ζ ≤ ε/(2*(1+F)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hz''
  obtain ⟨η,U,hη,hη',hs⟩ := fractional_test h (show 0 < k by omega) hf
    (show 0 < ε/12 by positivity)
  let ρ := min ζ (η*δ/4)
  let α := min ζ (1/2)
  have hr : 0 < ρ := by unfold ρ; positivity
  have ha : 0 < α := by unfold α; positivity
  filter_upwards [common_range hk U hd hz hz' hη hη' hr (min_le_left _ _)
    (min_le_right _ _) (α := α) (min_le_right _ _) (min_le_left _ _),hs (C := 2/δ) hr ha,
    eventually_gt_atTop 1] with X hc ht hx q hu h4 hh σ
  obtain ⟨hh',hU,had,hb,hg⟩ := hc hu h4 hh
  refine le_trans ?_ (ht hh' hU had hb hg σ)
  have hl := Real.log_pos hx
  have hx' := zero_lt_one.trans hx
  have h₁ := (height_range hk hx hg.pos hu (hd.le.trans hh)).1
  have h₂ : height k q X * F - ε ≤ (height k q X-ζ) * (F - 6*(ε/12)) := by
    linarith [mul_le_mul_of_nonneg_right h₁ he.le, mul_pos hz he]
  exact (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hx'.le hl.le)).trans_eq (by unfold F span; ring)

theorem root_lower (hx : 0 ≤ x) (hh : 0 ≤ y) (ha : 0 ≤ a)
    (hb : 1 ≤ b) (hc : 0 ≤ c) (he : 0 < ε)
    (h : x*(y*a-ε^2) ≤ (b*c)^2) :
    √x * (√y / b * √a - ε) ≤ c := by
  have hb' := zero_lt_one.trans_le hb
  have ht : √x * √y * √a ≤ b*c + √x * ε := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hx,Real.sq_sqrt hh,Real.sq_sqrt ha,
      add_sq,mul_pow (√x),Real.sq_sqrt hx]
    linarith [show 0 ≤ b*c*(√x*ε) by positivity]
  rw [mul_sub,← mul_div_right_comm,← mul_div_assoc,sub_le_iff_le_add,div_le_iff₀ hb']
  linarith [le_mul_of_one_le_left (show 0 ≤ √x*ε by positivity) hb]

theorem lower (h : UniformTwists) (hk : 2 ≤ k)
    (hf : BoundedVariationOn f (Set.Icc 0 2)) : Lower k f := by
  intro δ ε hd he
  filter_upwards [lower_squared h hk hf hd (show 0 < ε^2 by positivity),
    eventually_gt_atTop 1] with X ht hx q hu h4 hh σ
  exact root_lower (mul_nonneg (zero_lt_one.trans hx).le (Real.log_pos hx).le)
    (hd.le.trans hh) (energyOn_nonneg _ _) (factorialRoot_one k)
    (normAt_nonneg k q σ _) he (ht hu h4 hh σ)

end Fractional


end
end PrimeVariance
