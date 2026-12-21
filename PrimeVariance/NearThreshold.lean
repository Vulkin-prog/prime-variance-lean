module

public import PrimeVariance.Exceptional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A smaller exceptional set just below the two-thirds threshold -/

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

variable {η ξ : ℝ}

theorem power_scales (hx : 1 ≤ X) (hh : 0 < η) (hu : η ≤ 1/18) :
    Scales X (X^(2/3-η)) (X^(1/3+2*η)) η := by
  have hx' := zero_lt_one.trans_le hx
  refine ⟨hx,hh,Real.rpow_le_rpow_of_exponent_le hx (by linarith),
    Real.rpow_le_self_of_one_le hx (by linarith),?_,
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)⟩
  rw [div_mul_eq_mul_div, show X*X^η = X^(1+η) by rw [Real.rpow_add hx',Real.rpow_one],
    ← Real.rpow_sub hx', show (1+η)-(2/3-η) = 1/3+2*η by ring]

theorem power_width (hx : 0 < X) (η : ℝ) :
    Real.log (X^(1/3+2*η)*X^(2/3-η)/X) = η*Real.log X := by
  rw [← Real.rpow_add hx,show (1/3+2*η)+(2/3-η) = 1+η by ring,Real.rpow_add hx,
    Real.rpow_one,mul_div_cancel_left₀ _ hx.ne',Real.log_rpow hx]

theorem power_count (hx : 1 ≤ X) (hh : 0 < η) (he : 2 ≤ X^η) {E : Finset ℕ}
    (hc : Count E X (X^(2/3-η)) (X^(1/3+2*η)) η) :
    (E.card:ℝ) ≤ X^(7*η) := by
  have hx' := zero_lt_one.trans_le hx
  have hs : signalScale (X^(1/3+2*η)) (X^(2/3-η)) = 1 + X^(5*η) := by
    unfold signalScale
    rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_sub hx']
    push_cast
    ring_nf
  have ht := Real.one_le_rpow hx (show 0 ≤ 5*η by positivity)
  have he' : 1 + X^(5*η) ≤ X^η * X^(5*η) :=
    (show 1 + X^(5*η) ≤ 2*X^(5*η) by linarith).trans (by gcongr)
  apply hc.bound.trans
  rw [hs]
  exact (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ X^η)).trans_eq (by
    rw [← Real.rpow_add hx',← Real.rpow_add hx',show η+(η+5*η) = 7*η by ring])

/-- The uniform lower bound near the two-thirds threshold with at most X^ξ exceptions. -/
def Near (ξ : ℝ) : Prop :=
  ∃ η c : ℝ, 0 < η ∧ 0 < c ∧
    ∀ᶠ X : ℝ in atTop, ∃ E : Finset ℕ, (E.card:ℝ) ≤ X^ξ ∧
      ∀ {q : ℕ}, ∀ [NeZero q], X^(2/3-η) ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
        c*X*Real.log X ≤ V q X

theorem near_explicit (h : ExceptionalLower unitCut) (hh : 0 < η) (hu : η ≤ 1/18) :
    ∀ᶠ X : ℝ in atTop, ∃ E : Finset ℕ, (E.card:ℝ) ≤ X^(7*η) ∧
      ∀ {q : ℕ}, ∀ [NeZero q], X^(2/3-η) ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
        η/2*X*Real.log X ≤ V q X := by
  filter_upwards [h η (η/2) η hh (half_pos hh) hh,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hh).eventually (eventually_ge_atTop 2)]
    with X hs hx he
  obtain ⟨E,hE,hq⟩ := hs (power_scales hx hh hu)
  refine ⟨E,power_count hx hh he hE,?_⟩
  intro q hq₀ hl hu' ho
  have ht := (hq hl hu' ho).1
  rw [power_width (zero_lt_one.trans_le hx)] at ht
  exact le_trans (le_of_eq (by ring)) ht

theorem near (h : ExceptionalLower unitCut) (hξ : 0 < ξ) : Near ξ := by
  let η := min (ξ/7) (1/18)
  have hh : 0 < η := lt_min (by positivity) (by norm_num)
  have hl : 7*η ≤ ξ := by linarith [show η ≤ ξ/7 from min_le_left _ _]
  refine ⟨η,η/2,hh,half_pos hh,?_⟩
  filter_upwards [near_explicit h hh (min_le_right _ _), eventually_ge_atTop (1:ℝ)]
    with X hs hx
  obtain ⟨E,hE,hq⟩ := hs
  exact ⟨E,hE.trans (Real.rpow_le_rpow_of_exponent_le hx hl),hq⟩


end Exc

end Mixed

end
end PrimeVariance
