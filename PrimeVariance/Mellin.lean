module

public import PrimeVariance.LogSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier inversion for a smooth band and the transformed test -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}

abbrev Freq := ℝ × ℝ

def sH (H : ℝ) (v : Freq) : ℂ := (2-2*π*I*v.1)/H

def bH (H : ℝ) (v : Freq) : ℂ := (H:ℂ)⁻¹-2*π*I*v.2

def aH (H : ℝ) (v : Freq) : ℂ := sH H v - bH H v

def rho (H : ℝ) := 1/2+H⁻¹

@[simp] theorem re_sH (H : ℝ) (v : Freq) : (sH H v).re = 2/H := by
  rw [sH,div_eq_mul_inv,← Complex.ofReal_inv,div_eq_mul_inv]
  simp

@[simp] theorem re_bH (H : ℝ) (v : Freq) : (bH H v).re = H⁻¹ := by
  simp [bH, ← Complex.ofReal_inv]

@[simp] theorem re_aH (H : ℝ) (v : Freq) : (aH H v).re = H⁻¹ := by
  rw [aH,Complex.sub_re,re_sH,re_bH,div_eq_mul_inv]
  ring

theorem rho_mem (h : 2 ≤ H) : rho H ∈ Set.Icc (1/2:ℝ) 1 := by
  have hh : 0 < H := by linarith
  have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) h
  rw [one_div] at he
  unfold rho
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

def window (w : 𝓢(ℝ, ℂ)) (t : ℝ) : ℂ := Real.exp (2*t) * w t

theorem window_smooth (hw : HasCompactSupport (⇑w)) :
    ∃ V : 𝓢(ℝ, ℂ), ⇑V = window w := by
  have h : HasCompactSupport (window w) :=
    hw.mul_left (f := fun t : ℝ => (Real.exp (2*t) : ℂ))
  have hd : ContDiff ℝ (⊤ : ℕ∞) (window w) :=
    (Complex.ofRealCLM.contDiff.comp (f := fun t : ℝ => Real.exp (2*t)) (by fun_prop)).mul (w.smooth _)
  exact ⟨h.toSchwartzMap hd,rfl⟩

theorem window_integrals (hw : HasCompactSupport (⇑w)) :
    Integrable (window w) ∧ Integrable (𝓕 (window w)) ∧ Continuous (window w) := by
  obtain ⟨V,hV⟩ := window_smooth hw
  rw [← hV]
  refine ⟨V.integrable,?_,V.continuous⟩
  have he : Integrable (⇑(𝓕 V : 𝓢(ℝ, ℂ))) := (𝓕 V).integrable
  simpa only [SchwartzMap.fourier_coe] using he

def spectral (H L : ℝ) (w W : 𝓢(ℝ, ℂ)) (v : Freq) : ℂ :=
  (𝓕 (window w) v.1 * 𝓕 (logSpace (rho H) W) v.2) * exp (aH H v * L)

def damp (H d j : ℝ) (v : Freq) : ℂ := exp (-(aH H v*d + bH H v*j))

theorem norm_phase (H L : ℝ) (v : Freq) :
    ‖exp (aH H v * L)‖ = Real.exp (L/H) := by
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,re_aH,div_eq_mul_inv,mul_comm]

theorem norm_damp (H d j : ℝ) (v : Freq) :
    ‖damp H d j v‖ = Real.exp (-(d+j)/H) := by
  rw [damp,Complex.norm_exp]
  simp only [Complex.neg_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re, Complex.ofReal_im,
    mul_zero,sub_zero,re_aH,re_bH,div_eq_mul_inv]
  ring_nf

theorem spectral_continuous (hH : 2 ≤ H) (hw : HasCompactSupport (⇑w))
    (W : 𝓢(ℝ, ℂ)) (L : ℝ) : Continuous (spectral H L w W) := by
  have h₁ := continuous_fourier (window_integrals hw).1
  have h₂ := continuous_fourier (logSpace_int (rho_mem hH) W)
  unfold spectral aH sH bH
  fun_prop

theorem spectral_int (hH : 2 ≤ H) (hw : HasCompactSupport (⇑w))
    (W : 𝓢(ℝ, ℂ)) (L : ℝ) : Integrable (spectral H L w W) := by
  have hi := Integrable.mul_prod (window_integrals hw).2.1 (logSpace_fourier_int (rho_mem hH) W)
  apply (hi.norm.mul_const (Real.exp (L/H))).mono'
    (spectral_continuous hH hw W L).aestronglyMeasurable
  filter_upwards with v
  simp only [spectral,norm_mul,norm_phase,le_refl]


def wave (f : ℝ → ℂ) (t x : ℝ) : ℂ := exp (2*π*I*t*x) * 𝓕 f x

theorem wave_inv {f : ℝ → ℂ} (ht : Continuous f) (hf : Integrable f)
    (hi : Integrable (𝓕 f)) (t : ℝ) : (∫ x, wave f t x) = f t := by
  have he := congrFun (ht.fourierInv_fourier_eq hf hi) t
  rw [Real.fourierInv_eq'] at he
  apply Eq.trans _ he
  apply integral_congr_ae
  filter_upwards with x
  simp only [wave,Real.inner_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 2
  ring

theorem damp_split (H L d j : ℝ) (w W : 𝓢(ℝ, ℂ)) (v : Freq) :
    spectral H L w W v * damp H d j v =
      (wave (window w) ((d-L)/H) v.1 * wave (logSpace (rho H) W) (j+L-d) v.2) *
      exp ↑(-(2*((d-L)/H) + H⁻¹*(j+L-d))) := by
  simp only [spectral,damp,wave,aH,bH,sH,Complex.ofReal_neg,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat,
    mul_assoc]
  simp only [← mul_assoc]
  generalize 𝓕 (window w) v.1 = C
  generalize 𝓕 (logSpace (rho H) W) v.2 = D
  rw [mul_comm (exp _) C, mul_right_comm (C * _) _ D, mul_right_comm C (exp _) D]
  simp only [mul_assoc, ← Complex.exp_add]
  congr 3
  ring

theorem mellin_inv (hH : 2 ≤ H) (hw : HasCompactSupport (⇑w))
    (W : 𝓢(ℝ, ℂ)) (L d j : ℝ) :
    (∫ v, spectral H L w W v * damp H d j v) =
      w ((d-L)/H) * logSpace (1/2) W (j+L-d) := by
  simp_rw [damp_split]
  rw [integral_mul_const,Measure.volume_eq_prod,integral_prod_mul,
    wave_inv (window_integrals hw).2.2 (window_integrals hw).1 (window_integrals hw).2.1,
    wave_inv (logSpace_diff _ _).continuous (logSpace_int (rho_mem hH) _)
      (logSpace_fourier_int (rho_mem hH) _)]
  simp only [window,logSpace,← Complex.ofReal_exp]
  have he (z t : ℝ) : Real.exp (2*z) * Real.exp (rho H*t) * Real.exp (-(2*z+H⁻¹*t)) =
      Real.exp (1/2*t) := by rw [← Real.exp_add,← Real.exp_add]; unfold rho; ring_nf
  rw [← he ((d-L)/H),Complex.ofReal_mul,Complex.ofReal_mul]
  ring

end Gaussian

end
end PrimeVariance
