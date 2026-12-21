module

public import PrimeVariance.Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform Mellin estimates in the logarithmic coordinate -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}

/-- The factor ρ = 1/2 + 1/H in the logarithmic variable. -/
def logSpace (ρ : ℝ) (W : 𝓢(ℝ, ℂ)) (t : ℝ) : ℂ :=
  Real.exp (ρ*t) * W (Real.exp t)

def logDer (W : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (id : ℝ → ℝ) (SchwartzMap.derivCLM ℂ ℂ W)

@[simp] theorem logDer_apply (W : 𝓢(ℝ, ℂ)) (t : ℝ) :
    logDer W t = (t:ℂ) * deriv W t := by
  rw [logDer,SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id,
    SchwartzMap.derivCLM_apply,Complex.real_smul]
  rfl

theorem logSpace_deriv (ρ : ℝ) (W : 𝓢(ℝ, ℂ)) (t : ℝ) :
    HasDerivAt (logSpace ρ W) ((ρ:ℂ)*logSpace ρ W t + logSpace ρ (logDer W) t) t := by
  have hh := ((((hasDerivAt_id' t).const_mul ρ).exp).ofReal_comp).mul
    (((W.differentiable (Real.exp t)).hasDerivAt).scomp t (Real.hasDerivAt_exp t))
  simp only [logSpace,logDer_apply]
  convert hh using 1
  · rfl
  simp only [Function.comp_apply,Complex.ofReal_mul,Complex.ofReal_one,Complex.real_smul]
  ring

theorem logSpace_diff (ρ : ℝ) (W : 𝓢(ℝ, ℂ)) : Differentiable ℝ (logSpace ρ W) :=
  fun t => (logSpace_deriv ρ W t).differentiableAt

def envelope (W : 𝓢(ℝ, ℂ)) (t : ℝ) : ℝ :=
  (SchwartzMap.seminorm ℂ 0 0 W + SchwartzMap.seminorm ℂ 2 0 W) *
    Real.exp (-(1/2)*|t|)

theorem integrable_envelope (W : 𝓢(ℝ, ℂ)) : Integrable (envelope W) := by
  unfold envelope
  apply Integrable.const_mul
  rw [← integrableOn_univ, ← (Set.Iic_union_Ioi : Set.Iic (0:ℝ) ∪ Set.Ioi 0 = Set.univ)]
  apply IntegrableOn.union
  · apply (integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1/2) 0).congr_fun _ measurableSet_Iic
    intro t ht
    dsimp
    rw [abs_of_nonpos ht,neg_mul_neg]
  · apply (integrableOn_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0) 0).congr_fun _ measurableSet_Ioi
    intro t ht
    dsimp
    rw [abs_of_pos ht]

variable {ρ : ℝ}

theorem logSpace_le (hρ : ρ ∈ Set.Icc (1/2:ℝ) 1) (W : 𝓢(ℝ, ℂ)) (t : ℝ) :
    ‖logSpace ρ W t‖ ≤ envelope W t := by
  rw [logSpace,envelope,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  have h₀ : 0 ≤ SchwartzMap.seminorm ℂ 0 0 W := apply_nonneg _ _
  have h₂ : 0 ≤ SchwartzMap.seminorm ℂ 2 0 W := apply_nonneg _ _
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    have hh := W.norm_pow_mul_le_seminorm ℂ 2 (Real.exp t)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hh
    calc
      _ = Real.exp ((ρ-2)*t) * (Real.exp t ^ 2 * ‖W (Real.exp t)‖) := by
        rw [sq,← mul_assoc,← Real.exp_add,← Real.exp_add,show (ρ-2)*t+(t+t) = ρ*t by ring]
      _ ≤ Real.exp (-(1/2)*t) * (SchwartzMap.seminorm ℂ 0 0 W +
            SchwartzMap.seminorm ℂ 2 0 W) := by
        exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (by linarith [hρ.2] : ρ-2 ≤ -(1/2)) ht)) (hh.trans (le_add_of_nonneg_left h₀))
          (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  · rw [abs_of_nonpos (le_of_not_ge ht),neg_mul_neg,mul_comm]
    apply mul_le_mul ((W.norm_le_seminorm ℂ _).trans (le_add_of_nonneg_right h₂)) _
      (by positivity) (by positivity)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hρ.1 (le_of_not_ge ht))

theorem logSpace_int (hρ : ρ ∈ Set.Icc (1/2:ℝ) 1) (W : 𝓢(ℝ, ℂ)) :
    Integrable (logSpace ρ W) :=
  (integrable_envelope W).mono' (logSpace_diff ρ W).continuous.aestronglyMeasurable
    (Eventually.of_forall (logSpace_le hρ W))


theorem fourier_linear {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (a : ℂ)
    (x : ℝ) : 𝓕 (fun t => a * f t + g t) x = a * 𝓕 f x + 𝓕 g x := by
  rw [Real.fourier_eq,Real.fourier_eq f,Real.fourier_eq g]
  simp_rw [smul_add,Circle.smul_def,smul_eq_mul,mul_left_comm _ a]
  have hu := (Real.fourierIntegral_convergent_iff x).mpr hf
  have hv := (Real.fourierIntegral_convergent_iff x).mpr hg
  simp only [Circle.smul_def,smul_eq_mul] at hu hv
  rw [integral_add (hu.const_mul a) hv,integral_const_mul]

theorem logSpace_recursion (hρ : ρ ∈ Set.Icc (1/2:ℝ) 1) (W : 𝓢(ℝ, ℂ)) (x : ℝ) :
    𝓕 (logSpace ρ (logDer W)) x =
      (2 * π * I * x - (ρ:ℂ)) * 𝓕 (logSpace ρ W) x := by
  have hd : deriv (logSpace ρ W) =
      fun t => (ρ:ℂ)*logSpace ρ W t + logSpace ρ (logDer W) t :=
    funext fun _ => (logSpace_deriv _ _ _).deriv
  have hf := logSpace_int hρ W
  have hg := logSpace_int hρ (logDer W)
  have he := congrFun (Real.fourier_deriv hf (logSpace_diff ρ W) (by
    rw [hd]; exact (hf.const_mul _).add hg)) x
  rw [hd,fourier_linear hf hg,smul_eq_mul] at he
  rw [sub_mul,← he,add_sub_cancel_left]

theorem logSpace_step (hρ : ρ ∈ Set.Icc (1/2:ℝ) 1) (W : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (1+|x|) * ‖𝓕 (logSpace ρ W) x‖ ≤ 4 * ‖𝓕 (logSpace ρ (logDer W)) x‖ := by
  rw [logSpace_recursion hρ,norm_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h₁ := Complex.abs_re_le_norm (2 * π * I * x - (ρ:ℂ))
  have h₂ := Complex.abs_im_le_norm (2 * π * I * x - (ρ:ℂ))
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero,zero_mul,mul_one,zero_add,add_zero,sub_zero,zero_sub,abs_neg,abs_mul,
    abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans hρ.1)] at h₁ h₂
  linarith only [hρ.1,h₁,h₂,mul_le_mul_of_nonneg_right Real.two_le_pi (abs_nonneg x),
    abs_nonneg x]

theorem logSpace_decay (W : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ ρ ∈ Set.Icc (1/2:ℝ) 1, ∀ x : ℝ,
      (1+|x|)^n * ‖𝓕 (logSpace ρ W) x‖ ≤ B := by
  induction n generalizing W with
  | zero =>
    let B := ∫ t : ℝ, envelope W t
    refine ⟨|B|+1,by positivity,?_⟩
    intro ρ hρ x
    rw [pow_zero,one_mul]
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    have hh : (∫ t, ‖logSpace ρ W t‖) ≤ B :=
      integral_mono (logSpace_int hρ W).norm (integrable_envelope W) (logSpace_le hρ W)
    exact hh.trans (by linarith [le_abs_self B])
  | succ n ih =>
    obtain ⟨B,hB,h⟩ := ih (logDer W)
    refine ⟨4*B,by positivity,?_⟩
    intro ρ hρ x
    rw [pow_succ,mul_assoc]
    apply (mul_le_mul_of_nonneg_left (logSpace_step hρ W x) (by positivity :
      0 ≤ (1+|x|)^n)).trans
    rw [mul_left_comm _ 4]
    exact mul_le_mul_of_nonneg_left (h _ hρ _) (by norm_num)

/-- A fixed integrable majorant used for all the real frequency variables. -/
def major (x : ℝ) := ((1+|x|)^2)⁻¹

theorem major_pos (x : ℝ) : 0 < major x := by unfold major; positivity

theorem major_int : Integrable major := by
  have he := integrable_one_add_norm (μ := (volume : Measure ℝ))
    (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)
  convert he using 1
  funext x
  rw [Real.rpow_neg (by positivity), Real.rpow_two,Real.norm_eq_abs]
  rfl

theorem continuous_fourier {f : ℝ → ℂ} (h : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ h

theorem logSpace_fourier_int (hρ : ρ ∈ Set.Icc (1/2:ℝ) 1) (W : 𝓢(ℝ, ℂ)) :
    Integrable (𝓕 (logSpace ρ W)) := by
  obtain ⟨B,hB,h⟩ := logSpace_decay W 2
  apply (major_int.const_mul B).mono'
    (continuous_fourier (logSpace_int hρ W)).aestronglyMeasurable
  filter_upwards with x
  rw [major,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact h _ hρ x

end Gaussian

end
end PrimeVariance
