module

public import ProofNotes.SharpDecay
public import PrimeSpectral.Archimedean
public import Zeta23.ThmE.GammaFactsChiProof
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An integrable majorant for the archimedean factors -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.DensityProof
@[expose] public section

open MeasureTheory Mixed
variable {X Y Z K T A B D M R L a b t x y u v τ β η δ ε θ ν : ℝ}
variable {s : ℂ} {g : ℝ → ℝ} {f : ℝ → ℂ}
variable {i j k l m n q : ℕ}
open Zeta23 Zeta23.ThmE
variable {κ : ℕ} {C : ℝ}

theorem decay_integrable (he : 0 < ε) : Integrable (decay ε) := by
  have hh : (Module.finrank ℝ ℝ : ℝ) < 1+ε := by simpa using he
  have hi := integrable_one_add_norm (μ := (volume : Measure ℝ)) hh
  have heq : decay ε = fun t : ℝ => (1+‖t‖)^(-(1+ε)) := by
    funext t
    rw [decay,Real.norm_eq_abs, Real.rpow_neg (by positivity : 0 ≤ 1+|t|),one_div]
  rw [heq]
  exact hi

theorem gamma_tail (hc : 0 ≤ C) (he : 0 < ε) (ht : 1 ≤ |t|)
    (h : |muq κ 1 t - 1/(2*π)*Real.log (|t|/(2*π))| ≤ C/t^2) :
    |muq κ 1 t| ≤ (C+|Real.log (2*π)| + 1/ε)*(1+|t|)^ε := by
  have hp := Real.pi_pos
  have hz : 1 ≤ 2*π := by linarith [Real.pi_gt_three]
  have hw := Real.one_le_rpow (by linarith : 1 ≤ 1+|t|) he.le
  have ht' : 0 < |t| := by linarith
  have hj : 1 ≤ t^2 := by nlinarith only [sq_abs t,ht]
  have hh : C/t^2 ≤ C := div_le_self hc hj
  have h₁ := ((abs_sub_le (muq κ 1 t) (1/(2*π)*Real.log (|t|/(2*π))) 0))
  rw [sub_zero,sub_zero] at h₁
  refine h₁.trans ((add_le_add (h.trans hh) (le_refl _)).trans ?_)
  rw [abs_mul,abs_of_pos (by positivity : 0 < 1/(2*π)),Real.log_div ht'.ne' (by positivity)]
  have h₃ : |Real.log (|t|)| ≤ (1+|t|)^ε/ε := by
    rw [abs_of_nonneg (Real.log_nonneg ht)]
    exact (Real.log_le_log ht' (by linarith : |t| ≤ 1+|t|)).trans
      (Real.log_le_rpow_div (by positivity) he)
  have h₂ := (mul_le_of_le_one_left (abs_nonneg (Real.log |t|-Real.log (2*π)))
    (one_div_le_one_div_of_le zero_lt_one hz |>.trans_eq (one_div_one))).trans
      (abs_sub _ _)
  have h₄ : (1+|t|)^ε/ε = 1/ε*(1+|t|)^ε := by ring
  linarith only [h₂,h₃,h₄,le_mul_of_one_le_right hc hw,le_mul_of_one_le_right (abs_nonneg
    (Real.log (2*π))) hw]

theorem gamma_subpower (hκ : κ ≤ 1) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |muq κ 1 t| ≤ B*(1+|t|)^ε := by
  have hg := GammaChi.gammaFactsChi hκ (le_refl 1)
  obtain ⟨C,hC⟩ := hg.stirling
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.smooth.continuous.continuousOn (s := Set.Icc (-1:ℝ) 1))
  let B := |C|+|Real.log (2*π)|+1/ε
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨max |M| B,by positivity,fun t => ?_⟩
  rcases le_total |t| 1 with ht|ht
  · have hh := hM t (abs_le.mp ht)
    rw [Real.norm_eq_abs] at hh
    exact (hh.trans ((le_abs_self M).trans (le_max_left _ _))).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow
        (le_add_of_nonneg_right (abs_nonneg _)) he.le))
  · have hr := hC t ht
    rw [Nat.cast_one,one_mul] at hr
    exact (gamma_tail (abs_nonneg C) he ht (hr.trans
      (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ B) (by positivity))
end
end PrimeVariance.DensityProof
