module

public import PrimeVariance.FractionalWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The common range of the two test estimates -/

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

/-- The function h_k from Theorem 12.1. -/
def level (k : ℕ) (α : ℝ) := ((1 + 1/(k:ℝ))*α - 1)/2

def height (k q : ℕ) (X : ℝ) := level k (Real.log q / Real.log X)

def span (k q : ℕ) (X ζ : ℝ) := (height k q X-ζ)*Real.log X

theorem height_eq (hx : 1 < X) :
    2 * height k q X * Real.log X = (1 + 1/(k:ℝ))*Real.log q - Real.log X := by
  have hl := Real.log_pos hx
  unfold height level
  field_simp

theorem height_range (hk : 2 ≤ k) (hx : 1 < X) (hq : 0 < q)
    (hu : (q:ℝ) ≤ X) (hh : 0 ≤ height k q X) :
    height k q X ≤ 1 ∧ height k q X * Real.log X ≤ 3/2*Real.log q - Real.log X := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hc : 1 + 1/(k:ℝ) ≤ 3/2 := by
    have := (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hk')
    linarith
  have hp := Real.log_nonneg (by exact_mod_cast hq : (1:ℝ) ≤ q)
  have he := mul_le_mul_of_nonneg_right hc hp
  have hl := Real.log_pos hx
  have h := height_eq (k := k) (q := q) hx
  constructor
  · apply le_of_mul_le_mul_right _ hl
    linarith [Real.log_le_log (by positivity) hu]
  · linarith [mul_nonneg hh hl.le]

theorem edge_identity (hk : 0 < k) (hx : 1 < X) (hq : 0 < q) :
    Real.log ((Gaussian.edgeLength X q (span k q X ζ) ^ 2 / (X/q))^k) =
      Real.log q - 2*k*ζ*Real.log X := by
  have he : 0 < X := zero_lt_one.trans hx
  have hy : 0 < X/q := by positivity
  unfold Gaussian.edgeLength
  rw [Real.log_pow,Real.log_div (by positivity) hy.ne',Real.log_pow,
    Real.log_mul hy.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_div he.ne' (by positivity)]
  have hs := congrArg (fun z : ℝ => k*z) (height_eq (q := q) (k := k) hx)
  have h₀ : (k:ℝ) ≠ 0 := by positivity
  rw [mul_sub (k:ℝ),← mul_assoc (k:ℝ) (1 + 1/(k:ℝ)),mul_add (k:ℝ),mul_one,mul_one_div_cancel h₀] at hs
  unfold span
  push_cast
  linarith

theorem edge_gap (hk : 0 < k) (hx : 1 < X) (hq : 0 < q) (hz : 0 < ζ)
    (hα : α ≤ ζ) : (Gaussian.edgeLength X q (span k q X ζ) ^ 2 / (X/q))^k ≤ q * X^(-α) := by
  have he : 0 < X := zero_lt_one.trans hx
  have hp : 0 < Gaussian.edgeLength X q (span k q X ζ) := by unfold Gaussian.edgeLength; positivity
  rw [← Real.log_le_log_iff (by positivity) (by positivity),edge_identity hk hx hq,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow he]
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h := hα.trans (le_mul_of_one_le_left hz.le (show 1 ≤ 2*(k:ℝ) by linarith))
  linarith [mul_le_mul_of_nonneg_right h (Real.log_pos hx).le]


theorem span_lower (hx : 1 < X) (hz : ζ ≤ δ/2) (hh : δ ≤ height k q X) :
    δ/2 * Real.log X ≤ span k q X ζ :=
  mul_le_mul_of_nonneg_right (by linarith) (Real.log_pos hx).le

theorem room (hx : 1 < X) (hz : ζ ≤ δ/2) (hh : δ ≤ height k q X)
    (he : 0 < η) (hρ : ρ ≤ η*δ/4) : X^ρ ≤ Real.exp (η/2 * span k q X ζ) := by
  have ht := zero_lt_one.trans hx
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_rpow ht,Real.log_exp]
  linarith [mul_le_mul_of_nonneg_right hρ (Real.log_pos hx).le,
    mul_le_mul_of_nonneg_left (span_lower hx hz hh) he.le]

theorem edge_high (hk : 2 ≤ k) (hx : 1 < X) (hq : 0 < q)
    (hu : (q:ℝ) ≤ X) (hh : 0 ≤ height k q X) (hr : ρ ≤ ζ) :
    Gaussian.edgeLength X q (span k q X ζ) * X^ρ ≤ Real.sqrt q := by
  have he := zero_lt_one.trans hx
  unfold Gaussian.edgeLength span
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_div he.ne' (by positivity),Real.log_exp,Real.log_rpow he,Real.log_sqrt (by positivity)]
  linarith [(height_range hk hx hq hu hh).2,mul_le_mul_of_nonneg_right hr (Real.log_pos hx).le]

theorem small_power (hd : 0 < δ) (hα : α ≤ 1/2) :
    ∀ᶠ X : ℝ in atTop, (Real.log X)^α ≤ δ/2*Real.log X := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually
      (eventually_ge_atTop (2/δ))] with X hx h
  have he : 2/δ ≤ √(Real.log X) := h
  rw [div_le_iff₀ hd] at he
  refine (Real.rpow_le_rpow_of_exponent_le hx hα).trans ?_
  rw [← Real.sqrt_eq_rpow]
  have hs := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg (Real.log X))
  nlinarith [congrArg (fun z : ℝ => δ*z) (Real.sq_sqrt (zero_le_one.trans hx))]


theorem positive_modulus (hh : 0 < height k q X) : 0 < q := by
  by_contra! h
  have he := Nat.eq_zero_of_le_zero h
  simp [height,level,he] at hh
  norm_num at hh

theorem common_range (hk : 2 ≤ k) (U : ℝ) (hd : 0 < δ)
    (hz : 0 < ζ) (hz' : ζ ≤ δ/2) (he : 0 < η) (he' : η ≤ 1/3)
    (hρ : 0 < ρ) (hr : ρ ≤ ζ) (hr' : ρ ≤ η*δ/4) (hα : α ≤ 1/2) (ha : α ≤ ζ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, (q:ℝ) ≤ X → q % 4 ≠ 2 → δ ≤ height k q X →
    let H := span k q X ζ
    0 < H ∧ U ≤ H ∧ Gaussian.Admissible k q X H (2/δ) α ∧ X^ρ ≤ Real.exp (η/2 * H) ∧
      Gap q X X (X^ρ) (X/q * X^ρ) (Gaussian.edgeLength X q H) := by
  filter_upwards [eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (U/(δ/2))), (tendsto_rpow_atTop hρ).eventually (eventually_ge_atTop 6),
    small_power hd hα] with X hx hU h6 hs q hq h4 hh
  have hp := positive_modulus (hd.trans_le hh)
  have hl := span_lower hx hz' hh
  have h := (mul_pos (half_pos hd) (Real.log_pos hx)).trans_le hl
  have ht := room hx hz' hh he hr'
  have hy : 0 < X := zero_lt_one.trans hx
  refine ⟨h,((div_le_iff₀ (half_pos hd)).mp hU).trans ((mul_comm _ _).le.trans hl),
    ⟨hp,h4,hq,hs.trans hl,?_,edge_gap (by omega) hx hp hz ha⟩,ht,
    gap_full hp hq h6 le_rfl ?_ (edge_high hk hx hp hq (hd.le.trans hh) hr)⟩
  · rw [Real.log_div hy.ne' (by positivity)]
    have hn := Real.log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ q)
    refine (sub_le_self _ hn).trans ?_
    have ht' := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2/δ by positivity)
    rw [← mul_assoc,show 2/δ*(δ/2) = 1 by field_simp,one_mul] at ht'
    exact ht'
  · exact mul_le_mul_of_nonneg_left (ht.trans (Real.exp_le_exp.mpr
      (mul_le_of_le_one_left h.le (by linarith)))) (by positivity)

end Fractional

end
end PrimeVariance
