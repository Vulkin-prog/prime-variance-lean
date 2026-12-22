module

public import ProofNotes.LocalCounts
public import ProofNotes.CountingPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform projection for translated prime counts

A smooth cutoff supported in (0,1] vanishes at zero. Its Lipschitz bound
cancels the apparent singularity of the logarithmic ratio, even when the
left endpoint is zero. -/

open Finset Filter ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Mixed Vaughan

open MeasureTheory
variable {x X t Y y Z J : ℝ} {Φ : 𝓢(ℝ,ℂ)} {f : ℝ → ℂ}

theorem product_cap (J : ℝ) (Φ : 𝓢(ℝ,ℂ)) :
    ∃ B : ℝ, ∀ {f : ℝ → ℂ}, BoundedVariationOn f (Set.Icc 0 J) →
      (∀ t, ‖f t‖ ≤ 4) → Mixed.radius f J ≤ variationCap →
      Mixed.radius (product f Φ) J ≤ B := by
  let S := Set.Icc (0:ℝ) J
  let g := ⇑(Smooth.conjugate Φ)
  have hg : BoundedVariationOn g S := schwartz_bv _ _
  have hh (t : ℝ) : ‖g t‖ ≤ cutoffSize Φ := by
    simpa only [g,Smooth.conjugate_apply,RCLike.norm_conj] using phi_le Φ t
  let M := ENNReal.ofReal 4 * eVariationOn g S +
    ENNReal.ofReal (cutoffSize Φ) * ENNReal.ofReal variationCap
  have hm : M ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  refine ⟨4*cutoffSize Φ + M.toReal,?_⟩
  intro f hf h₁ h₂
  have hs : (eVariationOn f S).toReal ≤ variationCap :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans h₂
  have h₃ : eVariationOn f S ≤ ENNReal.ofReal variationCap :=
    (ENNReal.ofReal_toReal hf).symm.le.trans (ENNReal.ofReal_le_ofReal hs)
  have hv : eVariationOn (f • g) S ≤ M := by
    have hu := eVariationOn_smul_le (s := S) (f := f) (g := g)
      (C := ENNReal.ofReal 4) (D := ENNReal.ofReal (cutoffSize Φ))
      (fun t _ => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h₁ t))
      (fun t _ => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hh t))
    exact hu.trans (add_le_add le_rfl (mul_le_mul_right h₃ _))
  have hi : ‖product f Φ 0‖ ≤ 4*cutoffSize Φ := by
    rw [product,norm_mul,RCLike.norm_conj]
    exact mul_le_mul (h₁ _) (phi_le Φ _) (norm_nonneg _) (by norm_num)
  exact add_le_add hi (ENNReal.toReal_mono hm hv)

theorem ratio_relative (hy : 1 < Y) (ht : 0 < t) (h : t*Y ≤ y) :
    (ratio Y y - 1)*t ≤ 4/Real.log Y := by
  let d := max (Y^(1/4:ℝ)) y
  have hp := zero_lt_one.trans hy
  have hd : 0 < Real.log d := ratio_den hy y
  have hr := ratio_pos hy y
  have hl := Real.log_le_log (by positivity) (h.trans (le_max_right (Y^(1/4:ℝ)) y))
  change Real.log (t*Y) ≤ Real.log d at hl
  rw [Real.log_mul ht.ne' hp.ne'] at hl
  have hi := Real.log_le_self (show 0 ≤ t⁻¹ by positivity)
  rw [Real.log_inv] at hi
  have hh : (Real.log Y-Real.log d)*t ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith : Real.log Y-Real.log d ≤ t⁻¹) ht.le).trans_eq
      (inv_mul_cancel₀ ht.ne')
  have he : ratio Y y * Real.log d = Real.log Y := div_mul_cancel₀ _ hd.ne'
  rw [le_div_iff₀ (Real.log_pos hy)]
  calc
    _ = ratio Y y * ((Real.log Y-Real.log d)*t) := by
      linarith only [congrArg (fun z => z*t) he]
    _ ≤ ratio Y y := mul_le_of_le_one_right hr.le hh
    _ ≤ 4 := ratio_upper hy y

theorem product_close (hx : 0 ≤ x) (hz : 0 < Z) (hy : 1 < x+Z)
    (hΦ : Cutoff Φ 1) (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    ‖product (moving x Z) Φ t - product (fun _ => 1) Φ t‖ ≤ 4/Real.log (x+Z)*cutoffSize Φ := by
  have h₁ : t*(x+Z) ≤ x+t*Z := by nlinarith [ht.2]
  have h₂ : x+t*Z ≤ x+Z := by nlinarith [ht.2]
  have hc := ratio_relative hy ht.1 h₁
  have hm := sub_nonneg.mpr (ratio_lower hy h₂)
  have h := lipschitz_size Φ t 0
  rw [hΦ.negative 0 le_rfl,sub_zero,sub_zero,abs_of_pos ht.1,mul_comm] at h
  simp only [product,moving,← sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm,RCLike.norm_conj]
  refine (mul_le_mul_of_nonneg_left h hm).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (size_nonneg _)

theorem integral_close (hx : 0 ≤ x) (hz : 0 < Z) (hy : 1 < x+Z)
    (hΦ : Cutoff Φ 1) :
    ‖pairingIntegral (moving x Z) Φ 1 - pairingIntegral (fun _ => 1) Φ 1‖ ≤
      4/Real.log (x+Z) * cutoffSize Φ := by
  have hv := (moving_control hy hz).1
  have hs : Set.uIcc (0:ℝ) 1 ⊆ Set.Icc 0 1 := by rw [Set.uIcc_of_le zero_le_one]
  rw [pairingIntegral,pairingIntegral,← intervalIntegral.integral_sub
    ((product_bv hv Φ).intervalIntegrable hs) ((product_bv one_bv Φ).intervalIntegrable hs)]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t => product (moving x Z) Φ t - product (fun _ => 1) Φ t)
    (a := 0) (b := 1) (C := 4/Real.log (x+Z)*cutoffSize Φ) fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact product_close hx hz hy hΦ ht
  simpa only [sub_zero,abs_one,mul_one] using hh

end
end PrimeVariance.Unweighted
