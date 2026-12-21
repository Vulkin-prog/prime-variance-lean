module

public import PrimeVariance.ExceptionalRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exceptional mixed moment for a fixed choice of coefficients -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

namespace Exc

open scoped SchwartzMap
variable {X K P₀ P Q R H : ℝ} {a e u t h N j r d q : ℕ} {S U I : Finset ℕ}
  {b : ℕ → ℂ} {f : ℝ → ℂ} {Φ : 𝓢(ℝ, ℂ)} {c p : Sign}

variable {δ θ ν ε κ γ v τ : ℝ}

/-- Raw form used to pass from the q-normalisation to primitive averages. -/
theorem raw (h : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hΦ : Cutoff Φ 2) (ht : 0 < θ) (hn : 0 < ν) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℝ in atTop, ∀ {δ Q P : ℝ}, θ ≤ δ → Scales X Q P δ →
      ∀ {P₀ : ℝ}, X/Q * X^θ ≤ P₀ → P₀ ≤ P →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P (X^κ) →
      ∃ E : Finset ℕ, Count E X Q P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → ∀ σ,
          ‖(∑ χ ∈ family q σ, primeSum f 0 X 2 χ * conj (test I b Φ X χ)) -
            (family q σ).card * diagonal f 0 X 2 I b Φ‖ ≤ q*(X/X^κ) := by
  let κ := min (θ/16) (ν/40)
  have hk : 0 < κ := by unfold κ; positivity
  have hk₁ : κ*16 ≤ θ := (le_div_iff₀ (by norm_num : (0:ℝ) < 16)).mp (min_le_left _ _)
  have hk₂ : κ*40 ≤ ν := (le_div_iff₀ (by norm_num : (0:ℝ) < 40)).mp (min_le_right _ _)
  have hw : Cutoff (Smooth.conjugate Φ) 2 := fun t h' =>
    hΦ t (fun h'' => h' (by simp [h'']))
  refine ⟨κ,hk,?_⟩
  filter_upwards [inputs_range h hf hw hk,
    (tendsto_rpow_atTop hk).eventually (eventually_ge_atTop 64)]
    with X hi hx δ Q P hd s P₀ hb hc I b hI
  obtain ⟨E,he,hq⟩ := finite_tail hi hI (s.regime hd hk₁ hx hb hc)
  refine ⟨E,s.count (he.trans ?_),hq⟩
  rw [← Real.rpow_mul_natCast s.Xpos.le,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le s.height hk₂)
    (zero_le_one.trans (signalScale_one s.Qpos _))

/-- Proposition 8.1. The saving is independent of the block and the coefficients.
The estimates apply simultaneously to both signs. -/
def ExceptionalMixed (f : ℝ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (θ ν : ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℝ in atTop, ∀ {δ Q P : ℝ}, θ ≤ δ → Scales X Q P δ →
    ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b (X/Q * X^θ) P ((Real.log X)^3) →
    ∃ E : Finset ℕ, Count E X Q P ν ∧
      ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → ∀ σ,
        ‖(∑ χ ∈ family q σ, primeSum f 0 X 2 χ * conj (test I b Φ X χ)) / q -
          (((family q σ).card : ℂ) / q) * diagonal f 0 X 2 I b Φ‖ ≤ X ^ (1-κ)

theorem mixed (h : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hΦ : Cutoff Φ 2) (ht : 0 < θ) (hn : 0 < ν) : ExceptionalMixed f Φ θ ν := by
  obtain ⟨κ,hk,he⟩ := raw h hf hΦ ht hn
  refine ⟨κ,hk,?_⟩
  filter_upwards [he,log_cube hk] with X hu hl δ Q P hd s I b hI
  obtain ⟨E,hE,hm⟩ := hu hd s le_rfl (s.ordered hd) (hI.mono hl)
  refine ⟨E,hE,?_⟩
  intro q hq hqX hqE σ
  rw [Real.rpow_sub s.Xpos,Real.rpow_one]
  exact normalize (Nat.cast_pos.mp (s.Qpos.trans_le hq)) (hm hq hqX hqE σ)


end Exc

end Mixed

end
end PrimeVariance
