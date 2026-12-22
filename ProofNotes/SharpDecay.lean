module

public import ProofNotes.SharpIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single summable bound for the full range of heights -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.DensityProof
@[expose] public section

open MeasureTheory Mixed
variable {X Y Z K T A B D M R L a b t x y u v τ β η δ ε θ ν : ℝ}
variable {s : ℂ} {g : ℝ → ℝ} {f : ℝ → ℂ}
variable {i j k l m n q : ℕ}

def decay (ε t : ℝ) := 1 / (1 + |t|)^(1+ε)

theorem decay_pos (ε t : ℝ) : 0 < decay ε t := by unfold decay; positivity

theorem interpolate_decay (hx : 1 ≤ X) (he : 0 < ε) (he' : ε ≤ 1)
    (hb : 0 ≤ B) (h₁ : A*(1+|t|) ≤ B*X^ε) (h₂ : A*(1+|t|)^2 ≤ B*X) :
    A ≤ B*X^(2*ε)*decay ε t := by
  have hp := zero_lt_one.trans_le hx
  have ht : 0 < 1+|t| := by positivity
  rw [decay,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  rcases le_total (1+|t|) X with h|h
  · rw [Real.rpow_add ht,Real.rpow_one,← mul_assoc,two_mul,Real.rpow_add hp,← mul_assoc]
    exact mul_le_mul h₁ (Real.rpow_le_rpow ht.le h he.le) (by positivity) (by positivity)
  have hc : (1+|t|)^(ε-1) ≤ X^(ε-1) :=
    Real.rpow_le_rpow_of_nonpos hp h (sub_nonpos.mpr he')
  calc
    _ = A*(1+|t|)^2*(1+|t|)^(ε-1) := by
      rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_add ht]
      push_cast
      congr 2
      ring
    _ ≤ B*X*X^(ε-1) := mul_le_mul h₂ hc (by positivity) (by positivity)
    _ = B*X^ε := by rw [Real.rpow_sub hp,Real.rpow_one]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) hb

def transformCost (ε : ℝ) := 4/ε + 4 + 4*step₁ + 16*step₂

theorem transformCost_pos (he : 0 < ε) : 0 < transformCost ε := by
  have h₁ := step₁_nn
  have h₂ := step₂_nn
  unfold transformCost
  positivity

theorem four_rpow (hx : 1 ≤ X) (hu : u ≤ 1) :
    (4*X)^u ≤ 4*X^u := by
  have hp := zero_lt_one.trans_le hx
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hp.le]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) hu).trans_eq
      (Real.rpow_one _)) (by positivity)

theorem decay_cost (hx : 1 ≤ X) (he : 0 < ε) (hu : ε ≤ 1) :
    Real.log (4*X) + 2*step₁ ≤ transformCost ε * X^ε ∧
    Real.log (4*X) + 2*(2*step₁) + 16*X*step₂ ≤ transformCost ε * X := by
  have hp := zero_lt_one.trans_le hx
  have h₀ := step₁_nn
  have h₁ := step₂_nn
  have h₂ := Real.one_le_rpow hx he.le
  have hl := (Real.log_le_rpow_div (by positivity : 0 ≤ 4*X) he).trans
    (div_le_div_of_nonneg_right (four_rpow hx hu) he.le)
  unfold transformCost
  constructor
  · have hm : 4*X^ε/ε = 4/ε*X^ε := by ring
    rw [hm] at hl
    linarith only [hl,h₂,h₀,le_mul_of_one_le_right h₀ h₂, mul_nonneg h₁ (by linarith : 0 ≤ X^ε)]
  · have hm := Real.log_le_sub_one_of_pos (by positivity : 0 < 4*X)
    linarith only [hm,le_mul_of_one_le_right h₀ hx, mul_nonneg (by positivity : (0:ℝ) ≤ 4/ε) hp.le]

/-- No reciprocal of the zero itself occurs in this estimate. -/
theorem vertical_decay (hx : 1 ≤ X) (hj : 1 ≤ j) (hu : (j:ℝ) ≤ 2*X)
    (he : 0 < ε) (he' : ε ≤ 1) (hr : 0 ≤ s.re) (hr' : s.re ≤ 1) :
    ‖vertical (sharpCut X j) s‖ ≤ 4 * transformCost ε * X^(s.re+2*ε) * decay ε s.im := by
  have hp := zero_lt_one.trans_le hx
  have hc := transformCost_pos he
  obtain ⟨ha,hb,hd⟩ := sharp_strip hx hj hu hr
  obtain ⟨hl,hh⟩ := decay_cost hx he he'
  have hi := Complex.abs_im_le_norm s
  have hm : 0 ≤ (4*X)^s.re := by positivity
  have h₁ : ‖vertical (sharpCut X j) s‖ * (1+|s.im|) ≤
      transformCost ε * (4*X)^s.re * X^ε := by
    have hg := (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans hb
    linarith only [ha,hg,mul_le_mul_of_nonneg_right hl hm]
  have h₂ : ‖vertical (sharpCut X j) s‖ * (1+|s.im|)^2 ≤
      transformCost ε * (4*X)^s.re * X := by
    have hg := (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans hb
    have hh₂ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hi 2)
      (norm_nonneg _)).trans hd
    linarith only [ha,hg,hh₂,mul_le_mul_of_nonneg_right hh hm]
  have hv := decay_pos ε s.im
  refine (interpolate_decay hx he he' (by positivity) h₁ h₂).trans ?_
  rw [Real.rpow_add hp s.re]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (four_rpow hx hr') hc.le) (by positivity : 0 ≤ X^(2*ε)))
    hv.le).trans_eq (by ring)

end
end PrimeVariance.DensityProof
