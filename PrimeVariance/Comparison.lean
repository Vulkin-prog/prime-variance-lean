module

public import PrimeVariance.ChartError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Passing from pointwise arithmetic estimates to a moment asymptotic -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}
variable {σ τ : Equiv.Perm (Fin k)}
variable {v₁ v₂ : Freq} {T g : ℝ} {z : ℂ}
variable {V : Box k} {i j : Fin k}
variable {M : Box k → ℂ}
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {h a : ι → ℝ} {m : ι → Box k → ℂ}

structure ModelRange (H L C D : ℝ) (w W : 𝓢(ℝ, ℂ)) (M : Box k → ℂ) : Prop where
  height : 2 ≤ H
  lower : 0 ≤ L
  upper : L ≤ C*H
  cont : Continuous M
  integral : Integrable fun V : Box k => bundle (spectral H L w W) V * M V
  bound : CorrectionBound H D M

def Follows (l : Filter ι) (h : ι → ℝ) (m : ι → Box k → ℂ) :=
  ∀ (σ : Equiv.Perm (Fin k)) (V : Box k), distinct V →
    Tendsto (fun n => m n (chart (h n) σ V) / (h n:ℂ)^(2*k)) l (𝓝 (lead V))

omit [l.IsCountablyGenerated] in
theorem chart_vanish (hw : HasCompactSupport (⇑w)) (hh : Tendsto h l atTop)
    (hr : ∀ᶠ n in l, ModelRange (h n) (a n) C D w W (m n))
    (hf : Follows l h m) (σ : Equiv.Perm (Fin k)) (hd : distinct V) :
    Tendsto (fun n => chartError (h n) (a n) w W (m n) σ V) l (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := bundle_decay hw W C 0 k
  have he := (hf σ V hd).sub ((peaks_sum_limit hd σ).comp hh)
  simp only [Function.comp_def,sub_self,← sub_div] at he
  have hu := (tendsto_zero_iff_norm_tendsto_zero.mp he).const_mul B
  rw [mul_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [hr] with t ht
  have hp : 0 < h t := by linarith [ht.height]
  have hl := hb ht.height ht.upper (chart (h t) σ V)
  rw [pow_zero,one_mul] at hl
  simp only [chartError,discrepancy,norm_div,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (partition_pos hp σ _).le]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_of_le_one_right (by positivity) (partition_le hp _ _)).trans
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _))

theorem chart_int (hw : HasCompactSupport (⇑w)) (hd : 1 ≤ D)
    (hr : ModelRange H L C D w W M) (σ : Equiv.Perm (Fin k)) :
    Integrable (chartError H L w W M σ) := by
  obtain ⟨B,_,hb⟩ := chart_majorant hw W C hd k
  exact ((benchmark_int k).const_mul B).mono' (chart_meas hr.height hw hr.cont σ)
    (Eventually.of_forall (hb hr.height hr.upper hr.bound σ))

theorem chart_integral (hw : HasCompactSupport (⇑w)) (hd : 1 ≤ D)
    (hr : ModelRange H L C D w W M) (σ : Equiv.Perm (Fin k)) :
    (∫ V, chartError H L w W M σ V) =
    (∫ V, discrepancy H L w W M V * partition H σ V) / (H:ℂ)^k := by
  have hp : 0 < H := by linarith [hr.height]
  have hi := partition_int hp (discrepancy_int hr.height hw hr.integral) σ
  have hu := (chart_int hw hd hr σ).mul_const ((H:ℂ)^(2*k))
  simp only [chartError,div_mul_cancel₀ _ (by positivity : (H:ℂ)^(2*k) ≠ 0)] at hu
  unfold chartError
  rw [integral_div,integral_chart hp σ hi hu, mul_comm 2 k,pow_mul,sq]
  field_simp

theorem chart_integral_limit (hw : HasCompactSupport (⇑w)) (hd : 1 ≤ D)
    (hh : Tendsto h l atTop) (hr : ∀ᶠ n in l, ModelRange (h n) (a n) C D w W (m n))
    (hf : Follows l h m) (σ : Equiv.Perm (Fin k)) :
    Tendsto (fun n => ∫ V, chartError (h n) (a n) w W (m n) σ V) l (𝓝 0) := by
  obtain ⟨B,_,hb⟩ := chart_majorant hw W C hd k
  have he : (0:ℂ) = ∫ _ : Box k, (0:ℂ) := by simp
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun V => B*benchmark V) ?_ ?_
    ((benchmark_int k).const_mul B) ?_
  · filter_upwards [hr] with n ht
    exact (chart_int hw hd ht σ).aestronglyMeasurable
  · filter_upwards [hr] with n ht
    exact Eventually.of_forall (hb ht.height ht.upper ht.bound σ)
  · filter_upwards [ae_distinct k] with V hv
    exact chart_vanish hw hh hr hf σ hv


theorem discrepancy_limit (hw : HasCompactSupport (⇑w)) (hd : 1 ≤ D)
    (hh : Tendsto h l atTop) (hr : ∀ᶠ n in l, ModelRange (h n) (a n) C D w W (m n))
    (hf : Follows l h m) :
    Tendsto (fun n => (∫ V, discrepancy (h n) (a n) w W (m n) V) / (h n:ℂ)^k) l (𝓝 0) := by
  have ht := tendsto_finsetSum univ fun σ _ => chart_integral_limit hw hd hh hr hf σ
  simp only [sum_const_zero] at ht
  apply ht.congr'
  filter_upwards [hr] with t hs
  have hp : 0 < h t := by linarith [hs.height]
  rw [integral_partition hp (discrepancy_int hs.height hw hs.integral),sum_div]
  exact sum_congr rfl fun σ _ => chart_integral hw hd hs σ

def gaussianMass (k : ℕ) (w W : 𝓢(ℝ, ℂ)) :=
  (k.factorial:ℝ) * (Smooth.energy w * Smooth.energy W)^k

theorem compare (hw : HasCompactSupport (⇑w)) (hw' : ∀ t ≤ 0, w t = 0)
    (hΦ : ∀ t ≤ 0, Φ t = 0) (hd : 1 ≤ D) (hh : Tendsto h l atTop) (σ : Sign)
    (hr : ∀ᶠ n in l, ModelRange (h n) (a n) C D w (Smooth.G σ Φ) (m n))
    (hf : Follows l h m) :
    Tendsto (fun n => (∫ V, bundle (spectral (h n) (a n) w (Smooth.G σ Φ)) V *
      m n V) / (h n:ℂ)^k) l (𝓝 (gaussianMass k w Φ : ℂ)) := by
  have h₁ := discrepancy_limit hw hd hh hr hf
  have h₂ := (((poleMass_G hw' hΦ σ).comp hh).ofReal.pow k).const_mul (k.factorial:ℂ)
  have he := h₁.add h₂
  rw [zero_add] at he
  rw [gaussianMass,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow]
  apply he.congr'
  filter_upwards [hr] with t ht
  have hp : 0 < h t := by linarith [ht.height]
  have hi := allPoles_int ht.height hw (Smooth.G σ Φ) (a t) k
  simp only [discrepancy, mul_sub,integral_sub ht.integral hi,allPoles_integral
    ht.height ht.lower hw hw',Complex.ofReal_mul,mul_pow,Function.comp_apply]
  field_simp
  ring

end Gaussian

end
end PrimeVariance
