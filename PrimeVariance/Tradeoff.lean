module

public import PrimeVariance.DirectVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficient and the size of the exceptional set -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Tradeoff

open Mixed Exc
variable {η c ν δ X : ℝ} {E : Finset ℕ}

/-- Drop the lower endpoint by η in the exponent and prescribe the
coefficient c. The exceptional set is allowed an arbitrarily small
power loss on top of r. -/
def Bound (η c r : ℝ) : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ᶠ X : ℝ in atTop,
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ X^(r+ν) ∧
      ∀ {q : ℕ}, ∀ [NeZero q], X^(2/3-η) ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
        c * X * Real.log X ≤ V q X

def directRate (s : ℝ) := min (1/3+s) (max (1/6+2*s) (2/15+4*s))

theorem choose (hs : η+c < 1/6) (hn : 0 < ν) :
    ∃ δ : ℝ, 0 < δ ∧ η+c+2*δ ≤ 1/6 ∧ 5*δ ≤ ν := by
  refine ⟨min ((1/6-(η+c))/2) (ν/5), lt_min (by linarith) (by linarith), ?_, ?_⟩
  · linarith [min_le_left ((1/6-(η+c))/2) (ν/5)]
  · linarith [min_le_right ((1/6-(η+c))/2) (ν/5)]

theorem scales (hx : 1 ≤ X) (hh : 0 ≤ η) (hc : 0 < c)
    (hd : 0 < δ) (hg : η+c+2*δ ≤ 1/6) :
    Scales X (X^(2/3-η)) (X^(1/3+(η+c)+δ)) δ := by
  have hx' := zero_lt_one.trans_le hx
  refine ⟨hx, hd, Real.rpow_le_rpow_of_exponent_le hx (by linarith),
    Real.rpow_le_self_of_one_le hx (by linarith), ?_,
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)⟩
  rw [div_mul_eq_mul_div, show X*X^δ = X^(1+δ) by rw [Real.rpow_add hx',Real.rpow_one],
    ← Real.rpow_sub hx']
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

theorem width (hx : 0 < X) (η c δ : ℝ) :
    X * (Real.log (X^(1/3+(η+c)+δ)*X^(2/3-η)/X) - δ * Real.log X) =
    c * X * Real.log X := by
  rw [← Real.rpow_add hx, show 1/3+(η+c)+δ+(2/3-η) = 1+(c+δ) by ring, Real.rpow_add hx,
    Real.rpow_one,mul_div_cancel_left₀ _ hx.ne',Real.log_rpow hx]
  ring

theorem direct_count (hx : 1 < X) (hh : 0 ≤ η) (hc : 0 < c) (hd : 0 < δ) (hn : 5*δ ≤ ν)
    (h : Sift.DirectCount E X (X^(1/3+(η+c)+δ)) δ) :
    (E.card:ℝ) ≤ X^(directRate (η+c)+ν) := by
  have hx' := zero_lt_one.trans hx
  have he := h.first hx'
  rw [← Real.rpow_add hx'] at he
  have hf := h.improved hx (by positivity)
    (show (1:ℝ)/3 ≤ 1/3+(η+c)+δ by linarith) le_rfl
  unfold directRate
  rcases le_total (1/3+(η+c)) (max (1/6+2*(η+c)) (2/15+4*(η+c))) with hl|hr
  · rw [min_eq_left hl]
    exact he.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith))
  rw [min_eq_right hr]
  refine hf.trans (Real.rpow_le_rpow_of_exponent_le hx.le ?_)
  rw [← le_sub_iff_add_le]
  exact max_le (by linarith [le_max_left (1/6+2*(η+c)) (2/15+4*(η+c))])
    (by linarith [le_max_right (1/6+2*(η+c)) (2/15+4*(η+c))])

/-- The direct argument, including the break at η + c = 1/60. -/
theorem direct (hh : 0 ≤ η) (hc : 0 < c) (hs : η+c < 1/6) :
    Bound η c (directRate (η+c)) := by
  intro ν hn
  obtain ⟨δ, hd, hg, hd'⟩ := choose hs hn
  filter_upwards [Sift.theorem_1_3 unitCut_bv hd hd hd, eventually_gt_atTop (1:ℝ)]
    with X h hx
  obtain ⟨E, hE, hq⟩ := h (scales hx.le hh hc hd hg)
  refine ⟨E, direct_count hx hh hc hd hd' hE, ?_⟩
  intro q hq₀ hl hu ho
  exact (width (zero_lt_one.trans hx) η c δ).symm.le.trans (hq hl hu ho).1

theorem strong_count (hx : 1 < X) (hh : 0 ≤ η) (hc : 0 < c) (hd : 0 < δ)
    (hn : 5*δ ≤ ν) (he : 2 ≤ X^δ)
    (h : Count E X (X^(2/3-η)) (X^(1/3+(η+c)+δ)) δ) :
    (E.card:ℝ) ≤ X^(3*η+2*c+ν) := by
  have hx' := zero_lt_one.trans hx
  have heq : signalScale (X^(1/3+(η+c)+δ)) (X^(2/3-η)) = 1 + X^(3*η+2*c+2*δ) := by
    unfold signalScale
    rw [← Real.rpow_mul_natCast hx'.le, ← Real.rpow_sub hx']
    push_cast
    ring_nf
  have hb := Real.one_le_rpow hx.le (show 0 ≤ 3*η+2*c+2*δ by positivity)
  have ht := h.bound
  rw [heq] at ht
  calc
    _ ≤ X^δ * (1 + X^(3*η+2*c+2*δ)) := ht
    _ ≤ X^δ * (X^δ * X^(3*η+2*c+2*δ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (show 1 + X^(3*η+2*c+2*δ) ≤ 2 * X^(3*η+2*c+2*δ) by linarith).trans (by gcongr)
    _ ≤ _ := by
      rw [← Real.rpow_add hx', ← Real.rpow_add hx']
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)

/-- For fixed c the exponent from the nonvanishing estimate is 3η + 2c. -/
theorem strong (h : ExceptionalLower unitCut) (hh : 0 ≤ η) (hc : 0 < c)
    (hs : η+c < 1/6) : Bound η c (3*η+2*c) := by
  intro ν hn
  obtain ⟨δ, hd, hg, hd'⟩ := choose hs hn
  filter_upwards [h δ δ δ hd hd hd, eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 2)] with X hu hx he
  obtain ⟨E, hE, hq⟩ := hu (scales hx.le hh hc hd hg)
  refine ⟨E, strong_count hx hh hc hd hd' he hE, ?_⟩
  intro q hq₀ hl hu ho
  exact (width (zero_lt_one.trans hx) η c δ).symm.le.trans (hq hl hu ho).1

end Tradeoff


end
end PrimeVariance
