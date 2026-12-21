module

public import PrimeVariance.Pole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Evaluation and limiting mass of one pairing -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}

def partialMass (W : 𝓢(ℝ, ℂ)) (t : ℝ) :=
  ∫ v in Set.Ioi (Real.exp (-t)), ‖W v‖^2

def positiveMass (W : 𝓢(ℝ, ℂ)) := ∫ v in Set.Ioi (0 : ℝ), ‖W v‖^2

theorem exp_intervals : Monotone fun t : ℝ => Set.Ioi (Real.exp (-t)) :=
  fun _ _ hle => Set.Ioi_subset_Ioi (Real.exp_le_exp.mpr (neg_le_neg hle))

theorem partial_mono (W : 𝓢(ℝ, ℂ)) : Monotone (partialMass W) := by
  intro t u ht
  exact setIntegral_mono_set (Smooth.integrable_sq W).integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _) (exp_intervals ht).eventuallySubset

theorem partial_limit (W : 𝓢(ℝ, ℂ)) :
    Tendsto (partialMass W) atTop (𝓝 (positiveMass W)) := by
  have he : (⋃ t : ℝ, Set.Ioi (Real.exp (-t))) = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_Ioi]
    refine ⟨fun ⟨t,ht⟩ => (Real.exp_pos _).trans ht,fun hx => ?_⟩
    exact ⟨-Real.log x + 1,(Real.lt_log_iff_exp_lt hx).mp (by linarith)⟩
  have ht := tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioi) exp_intervals
    (Smooth.integrable_sq W).integrableOn
  rw [he] at ht
  exact ht

theorem partial_eval (W : 𝓢(ℝ, ℂ)) (L d : ℝ) :
    (∫ j, ‖logSpace (1/2) W (j+L-d)‖^2 ∂positiveLine) = partialMass W (d-L) := by
  let f (j : ℝ) := Real.exp (j+L-d)
  have he : f '' Set.Ioi 0 = Set.Ioi (Real.exp (-(d-L))) := by
    ext x
    simp only [Set.mem_image,Set.mem_Ioi]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact Real.exp_lt_exp.mpr (by linarith)
    · intro hx
      have hh := (Real.exp_pos _).trans hx
      rw [← Real.lt_log_iff_exp_lt hh] at hx
      refine ⟨Real.log x - L + d,by linarith,?_⟩
      unfold f
      rw [show Real.log x - L + d + L - d = Real.log x by ring, Real.exp_log hh]
  have hi : Function.Injective f := by
    intro x y heq
    have := Real.exp_injective heq
    linarith
  have hd (j : ℝ) : HasDerivAt f (f j) j := by
    simpa only [one_mul,mul_one] using (((hasDerivAt_id' j).add_const L).sub_const d).exp
  unfold partialMass positiveLine
  rw [← he,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun j _ => (hd j).hasDerivWithinAt) hi.injOn]
  apply integral_congr_ae
  filter_upwards with j
  simp only [logSpace,f,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow,abs_of_pos (Real.exp_pos _),smul_eq_mul]
  rw [sq (Real.exp _),← Real.exp_add,show 1/2*(j+L-d)+1/2*(j+L-d)=j+L-d by ring]

def poleMass (H : ℝ) (w W : 𝓢(ℝ, ℂ)) :=
  ∫ t : ℝ, ‖w t‖^2 * partialMass W (H*t)

theorem real_integral (hh : 2 ≤ H) (hL : 0 ≤ L) (hw : HasCompactSupport (⇑w))
    (hw' : ∀ t ≤ 0, w t = 0) (W : 𝓢(ℝ, ℂ)) :
    (∫ x, pairReal H L w W x ∂quadrant) = H*poleMass H w W := by
  have hp : 0 < H := by linarith
  let f (t : ℝ) := ‖w t‖^2 * partialMass W (H*t)
  have he (d : ℝ) : (∫ j, pairReal H L w W (d,j) ∂positiveLine) = f ((d-L)/H) := by
    simp only [pairReal,integral_const_mul,partial_eval,f,mul_div_cancel₀ _ hp.ne']
  rw [quadrant,integral_prod _ (pairReal_int hh hw W L)]
  simp_rw [he]
  have hzero (d : ℝ) (hd : d ∉ Set.Ioi (0:ℝ)) : f ((d-L)/H) = 0 := by
    have h₀ : d ≤ 0 := not_lt.mp hd
    simp [f,hw' _ (div_nonpos_of_nonpos_of_nonneg (by linarith : d-L ≤ 0) hp.le)]
  rw [positiveLine,setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    integral_sub_right_eq_self (fun x => f (x/H)), Measure.integral_comp_div f,abs_of_pos hp,
    smul_eq_mul]
  rfl


theorem positive_G (σ : Sign) (hΦ : ∀ t ≤ 0, Φ t = 0) :
    positiveMass (Smooth.G σ Φ) = Smooth.energy Φ := by
  let W := Smooth.G σ Φ
  have he : (fun t : ℝ => -t) '' Set.Ioi 0 = Set.Iio 0 := by
    ext x
    simp
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id' x).neg
  have hf : (∫ x in Set.Iio (0:ℝ), ‖W x‖^2) = positiveMass W := by
    rw [← he,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (hd x).hasDerivWithinAt) neg_injective.injOn]
    simp only [W,abs_neg,abs_one,one_smul,Smooth.G_neg_norm,positiveMass]
  have hi := Smooth.integrable_sq W
  have ha := intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn
  rw [integral_Iic_eq_integral_Iio,hf] at ha
  change positiveMass W + positiveMass W = Smooth.energy W at ha
  rw [show Smooth.energy W = 2*Smooth.energy Φ from Smooth.energy_G σ Φ hΦ] at ha
  change positiveMass W = _
  linarith

theorem poleMass_limit (hw : ∀ t ≤ 0, w t = 0) (W : 𝓢(ℝ, ℂ)) :
    Tendsto (fun H => poleMass H w W) atTop (𝓝 (Smooth.energy w * positiveMass W)) := by
  unfold poleMass Smooth.energy
  rw [← integral_mul_const]
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖w t‖^2 * Smooth.energy W)
  · filter_upwards with H
    exact (((w.continuous.norm.pow 2).measurable).mul
      ((partial_mono W).measurable.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  · filter_upwards with H
    filter_upwards with t
    have hh : 0 ≤ partialMass W (H*t) := integral_nonneg fun _ => sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hh)]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (Smooth.integrable_sq W)
      (Eventually.of_forall fun _ => sq_nonneg _)) (sq_nonneg _)
  · exact (Smooth.integrable_sq w).mul_const _
  · filter_upwards with t
    by_cases ht : 0 < t
    · exact tendsto_const_nhds.mul ((partial_limit W).comp (tendsto_id.atTop_mul_const ht))
    · simp [hw t (le_of_not_gt ht)]

theorem poleMass_G (hw : ∀ t ≤ 0, w t = 0) (hΦ : ∀ t ≤ 0, Φ t = 0) (σ : Sign) :
    Tendsto (fun H => poleMass H w (Smooth.G σ Φ)) atTop (𝓝 (Smooth.energy w * Smooth.energy Φ)) :=
  (positive_G σ hΦ) ▸ poleMass_limit hw (Smooth.G σ Φ)

theorem one_pair (hh : 2 ≤ H) (hL : 0 ≤ L) (hw : HasCompactSupport (⇑w))
    (hw' : ∀ t ≤ 0, w t = 0) (W : 𝓢(ℝ, ℂ)) :
    (∫ p : Freq × Freq, spectral H L w W p.1 * conj (spectral H L w W p.2) *
      pole H p.1 p.2) = ↑(H*poleMass H w W) := by
  rw [pole_integral hh hw, real_integral hh hL hw hw']

end Gaussian

end
end PrimeVariance
