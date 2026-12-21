module

public import PrimeVariance.Modulation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Both sides of the paired estimate for translated cutoffs -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Vaughan

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}

open Smooth Paired

structure Profile (W : 𝓢(ℝ,ℂ)) (A : ℝ) : Prop where
  nn : 0 ≤ A
  direct : TwoSteps (conjugate W) A
  dual : TwoSteps (𝓕 W) A

theorem profile (ha : 0 ≤ A) (h : ∀ x : ℝ, (1+|x|)^4 * ‖deriv W x‖ ≤ A)
    (h' : ∀ x : ℝ, (1+|x|)^4 * ‖deriv (⇑(𝓕 W : 𝓢(ℝ,ℂ))) x‖ ≤ A) :
    Profile W (16*A) :=
  ⟨by positivity, conjugate_steps (two_steps_of_deriv h),two_steps_of_deriv h'⟩

theorem compact_slope (h : Exc.Regular W A) (hc : ∀ x : ℝ, 4 < |x| → W x = 0)
    (x : ℝ) : (1+|x|)^4 * ‖deriv W x‖ ≤ 625*A := by
  have ha := h.nn
  by_cases hx : |x| ≤ 4
  · obtain ⟨V,_,h₁,_,hb,_⟩ := h.diff
    rw [(h₁ x).deriv]
    have h₀ : (1+|x|)^4 ≤ 625 :=
      (pow_le_pow_left₀ (by positivity) (show 1+|x| ≤ 5 by linarith) 4).trans (by norm_num)
    exact mul_le_mul h₀ (hb x) (norm_nonneg _) (by norm_num)
  · have he : ⇑W =ᶠ[𝓝 x] fun _ => 0 :=
      (continuous_abs.continuousAt.eventually (lt_mem_nhds (not_le.mp hx))).mono hc
    rw [he.deriv_eq,deriv_const',norm_zero,mul_zero]
    positivity

theorem shift_off (hΦ : Cutoff Φ 2) {u : ℝ} (hu : |u| ≤ 2) (x : ℝ) (hx : 4 < |x|) :
    shift Φ u x = 0 := by
  rw [shift_apply]
  by_contra he
  obtain ⟨h₁,h₂⟩ := hΦ _ he
  rw [abs_le] at hu
  exact (not_le_of_gt hx) (abs_le.mpr ⟨by linarith, by linarith⟩)

structure Shifts (Φ : 𝓢(ℝ,ℂ)) (A : ℝ) : Prop where
  pos : 0 < A
  one : ∀ u : ℝ, |u| ≤ 2 → Profile (shift Φ u) A
  two : ∀ u v : ℝ, |u| ≤ 2 → |v| ≤ 2 → Profile (shift Φ u - shift Φ v) (A*|u-v|)

theorem shifts (hΦ : Cutoff Φ 2) : ∃ A, Shifts Φ A := by
  obtain ⟨A,hA,h₁,h₂⟩ := Exc.regular_shifts Φ
  obtain ⟨B,hB⟩ := decay Φ
  have hn := hB.nn
  let C := 625*A + 144*B + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨16*C,⟨by positivity,?_,?_⟩⟩
  · intro u hu
    have hr : Exc.Regular (shift Φ u) A := by
      simpa only [show ⇑(shift Φ u) = fun x => Φ (x + -u) by rfl] using h₁ (-u)
    exact profile hc.le
      (fun x => (compact_slope hr (shift_off hΦ hu) x).trans (by unfold C; linarith))
      (fun x => (hB.shift_bound hu x).trans (by unfold C; linarith))
  · intro u v hu hv
    have hr : Exc.Regular (shift Φ u - shift Φ v : 𝓢(ℝ,ℂ)) (A*|u-v|) := by
      have hh := h₂ (-u) (-v)
      rw [show -u - -v = -(u-v) by ring,abs_neg] at hh
      exact hh
    have hz (x : ℝ) (hx : 4 < |x|) : (shift Φ u - shift Φ v : 𝓢(ℝ,ℂ)) x = 0 := by
      rw [sub_apply,shift_off hΦ hu x hx,shift_off hΦ hv x hx,sub_zero]
    rw [mul_assoc]
    refine profile (by positivity) (fun x => (compact_slope hr hz x).trans ?_)
      (fun x => (hB.shift_diff hu v x).trans ?_)
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (abs_nonneg _)
    · exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (abs_nonneg _)


theorem scale_steps {z : ℂ} (h : StepBound W A) : StepBound (z • W) (‖z‖*A) := by
  intro R H hr hl hu n
  simp only [Paired.step,Paired.sample,smul_apply,smul_eq_mul,← mul_sub,norm_mul]
  rw [mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h hr hl hu n) (norm_nonneg _)

theorem Profile.scale (h : Profile W A) (z : ℂ) : Profile (z • W) (‖z‖*A) := by
  have he : conjugate (z • W) = conj z • conjugate W := by
    ext x; simp [conjugate_apply,smul_apply,smul_eq_mul]
  have hr (U : 𝓢(ℝ,ℂ)) (w : ℂ) : reflect (w • U) = w • reflect U := by
    ext x; simp [reflect_apply,smul_apply]
  refine ⟨mul_nonneg (norm_nonneg _) h.nn,?_,?_⟩
  · rw [he,← Complex.norm_conj z]
    refine ⟨scale_steps h.direct.pos,?_⟩
    rw [hr]; exact scale_steps h.direct.neg
  · rw [FourierTransform.fourier_smul]
    refine ⟨scale_steps h.dual.pos,?_⟩
    rw [hr]; exact scale_steps h.dual.neg

theorem Profile.rescale (hz : 0 < x) (h : Profile W (A*x)) :
    Profile (((x:ℂ)⁻¹) • W) A := by
  simpa only [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,
    inv_mul_eq_div,mul_div_cancel_right₀ _ hz.ne'] using h.scale (x:ℂ)⁻¹

theorem Ksum_smul (W : 𝓢(ℝ,ℂ)) (z : ℂ) (H : ℝ) (χ : DC q) :
    Ksum (z • W) H χ = z * Ksum W H χ := by
  rw [Ksum,Ksum,← tsum_mul_left]
  exact tsum_congr fun j => by rw [smul_apply,smul_eq_mul,mul_left_comm]

end Vaughan

end
end PrimeVariance
