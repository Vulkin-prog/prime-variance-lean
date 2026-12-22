module

public import ProofNotes.SharpNorms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integration by parts for the transform on the closed strip -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.DensityProof
@[expose] public section

open MeasureTheory Mixed
variable {X Y Z K T A B D M R L a b t x y u v τ β η δ ε θ ν : ℝ}
variable {s : ℂ} {g : ℝ → ℝ} {f : ℝ → ℂ}
variable {i j k l m n q : ℕ}

def vertical (g : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ t : ℝ, (g t : ℂ) * Complex.exp (s*(t:ℂ))

theorem integrable_product (hg : Continuous g) (hc : HasCompactSupport g)
    (hf : Continuous f) : Integrable ((fun t => (g t : ℂ)) * f) := by
  have hh : HasCompactSupport (fun t => (g t : ℂ)) :=
    hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  exact ((Complex.continuous_ofReal.comp hg).mul hf).integrable_of_hasCompactSupport hh.mul_right

theorem vertical_step (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (s : ℂ) :
    vertical g s * s = -vertical (deriv g) s := by
  have ha (t : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (s*(t:ℂ)))
      (Complex.exp (s*(t:ℂ))*s) t := by
    simpa using (((hasDerivAt_id' t).ofReal_comp.const_mul s).cexp)
  have he (t : ℝ) : HasDerivAt (fun t : ℝ => (g t:ℂ)) (↑(deriv g t):ℂ) t :=
    ((hg.differentiable one_ne_zero) t).hasDerivAt.ofReal_comp
  have hh : Continuous (fun t : ℝ => Complex.exp (s*(t:ℂ))) := by fun_prop
  unfold vertical
  rw [← integral_mul_const]
  simp_rw [mul_assoc]
  exact integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _ => he t) (fun t _ => ha t)
    (integrable_product hg.continuous hc (hh.mul continuous_const))
    (integrable_product (hg.continuous_deriv le_rfl) hc.deriv hh)
    (integrable_product hg.continuous hc hh)

theorem vertical_estimate (hg : Continuous g) (hc : HasCompactSupport g)
    (hs : tsupport g ⊆ Set.Icc 0 (Real.log (4*X))) (hx : 0 < X)
    (hr : 0 ≤ s.re) :
    ‖vertical g s‖ ≤ (∫ t, ‖g t‖) * (4*X)^s.re := by
  have hi := integrable_product hg hc
    (by fun_prop : Continuous (fun t : ℝ => Complex.exp (s*(t:ℂ))))
  unfold vertical
  rw [← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans (integral_mono hi.norm
    ((hg.integrable_of_hasCompactSupport hc).norm.mul_const _) fun t => ?_)
  change ‖(g t:ℂ) * Complex.exp (s*(t:ℂ))‖ ≤ ‖g t‖ * (4*X)^s.re
  by_cases h : g t = 0
  · simp [h]
  have ht := (hs (subset_tsupport _ h)).2
  rw [norm_mul,Complex.norm_real,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Real.rpow_def_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_left ht hr).trans_eq (mul_comm _ _))) (norm_nonneg _)

theorem sharp_strip (hx : 1 ≤ X) (hj : 1 ≤ j) (hu : (j:ℝ) ≤ 2*X) (hr : 0 ≤ s.re) :
    ‖vertical (sharpCut X j) s‖ ≤ Real.log (4*X)*(4*X)^s.re ∧
    ‖vertical (sharpCut X j) s‖*‖s‖ ≤ 2*step₁*(4*X)^s.re ∧
    ‖vertical (sharpCut X j) s‖*‖s‖^2 ≤ 16*X*step₂*(4*X)^s.re := by
  have h := sharp_smooth X j
  have hc := sharp_compact hx hj hu
  have hs : tsupport (sharpCut X j) ⊆ Set.Icc 0 (Real.log (4*X)) :=
    closure_minimal (sharp_support hx hj hu) isClosed_Icc
  have h₁ := smooth_once h
  have hX := zero_lt_one.trans_le hx
  have hp : 0 ≤ (4*X)^s.re := by positivity
  have he := vertical_step (h.of_le (by norm_num)) hc s
  have hf := vertical_step h₁ hc.deriv s
  refine ⟨(vertical_estimate h.continuous hc hs hX hr).trans
    (mul_le_mul_of_nonneg_right (sharp_l1 hx hj hu) hp),?_,?_⟩
  · rw [← norm_mul,he,norm_neg]
    exact (vertical_estimate h₁.continuous hc.deriv (tsupport_deriv_subset.trans hs) hX hr).trans
      (mul_le_mul_of_nonneg_right (sharp_d1_l1 hX j) hp)
  · rw [sq,← mul_assoc,← norm_mul,he,norm_neg,← norm_mul,hf,norm_neg]
    exact (vertical_estimate (h₁.continuous_deriv le_rfl) hc.deriv.deriv
      (tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hs)) hX hr).trans
        (mul_le_mul_of_nonneg_right (sharp_d2_l1 hX j) hp)
end
end PrimeVariance.DensityProof
