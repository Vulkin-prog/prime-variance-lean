module

public import PrimeVariance.AbelWeights
public import PrimeVariance.Schwartz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smooth samples, their first differences and Abel summation -/

open Finset Filter
open scoped SchwartzMap Topology
noncomputable section
namespace PrimeVariance
namespace Paired
@[expose] public section

def sample (W : 𝓢(ℝ, ℂ)) (H : ℝ) (j : ℕ) : ℂ := W (((j : ℝ) + 1) / H)

def step (W : 𝓢(ℝ, ℂ)) (H : ℝ) (j : ℕ) : ℂ := sample W H j - sample W H (j + 1)

/-- The positive half of the weighted character sum. -/
def positive (W : 𝓢(ℝ, ℂ)) (H : ℝ) (ω : ℕ → ℂ) : ℂ :=
  ∑' j : ℕ, ω (j + 1) * sample W H j

theorem derivative_decay (W : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, (1 + |x|) ^ 4 * ‖fderiv ℝ W x‖ ≤ C := by
  let c := (2 : ℝ) ^ 4 * ((Iic ((4, 1) : ℕ × ℕ)).sup fun m =>
    SchwartzMap.seminorm ℝ m.1 m.2) W
  refine ⟨max 1 c, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x => ?_⟩
  apply le_trans _ (le_max_right _ _)
  simpa only [Real.norm_eq_abs, norm_iteratedFDeriv_one] using
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4,1)) le_rfl le_rfl W x

def StepBound (W : 𝓢(ℝ, ℂ)) (C : ℝ) : Prop :=
  ∀ {R H : ℝ}, 0 < R → R ≤ H → H ≤ 2 * R →
    ∀ j, ‖step W H j‖ ≤ C * weight R j / ratio R j ^ 2

theorem StepBound.mono {W : 𝓢(ℝ, ℂ)} {C C' : ℝ}
    (h : StepBound W C) (hc : C ≤ C') : StepBound W C' := by
  intro R H hr hl hu j
  exact (h hr hl hu j).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (weight_pos hr j).le) (sq_nonneg _))

theorem step_of_decay {W : 𝓢(ℝ, ℂ)} {C : ℝ}
    (h : ∀ t : ℝ, (1+|t|)^4 * ‖fderiv ℝ W t‖ ≤ C) : StepBound W (16*C) := by
  intro R H hR h₁ h₂ j
  have hH := hR.trans_le h₁
  let x := ((j : ℝ) + 1) / H
  let y := ((j + 1 : ℕ) + (1 : ℝ)) / H
  have hxy : y - x = 1 / H := by unfold x y; push_cast; ring
  have hxy' : x ≤ y := sub_nonneg.mp (by rw [hxy]; positivity)
  have hg := ratio_ge hR j
  have hgp : 0 < ratio R j := by linarith
  have hl : ratio R j ≤ 2 * (1 + x) := by
    have h' : ((j : ℝ) + 1) / R ≤ 2 * x := by
      dsimp [x]
      field_simp
      linarith
    unfold ratio
    linarith
  have hd (t : ℝ) (ht : t ∈ Set.Icc x y) :
      ‖fderiv ℝ W t‖ ≤ 16 * C / ratio R j ^ 4 := by
    have h' : ratio R j ≤ 2 * (1 + |t|) :=
      by linarith [ht.1, le_abs_self t]
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hgp.le h' 4) (norm_nonneg _)) ?_
    rw [mul_pow, mul_assoc]
    linarith only [h t]
  have hm := (convex_Icc x y).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => W.differentiable t) hd (Set.left_mem_Icc.mpr hxy') (Set.right_mem_Icc.mpr hxy')
  rw [hxy, Real.norm_eq_abs, abs_of_pos (by positivity)] at hm
  change ‖W x - W y‖ ≤ _
  rw [norm_sub_rev]
  apply hm.trans
  rw [weight]
  field_simp
  exact mul_le_mul_of_nonneg_left h₁ ((mul_nonneg (by positivity) (norm_nonneg _)).trans (h x))

/-- One envelope works for every scale in [R,2R], even when R < 1. -/
theorem step_bound (W : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R H : ℝ}, 0 < R → R ≤ H → H ≤ 2 * R →
    ∀ j, ‖step W H j‖ ≤ C * weight R j / ratio R j ^ 2 := by
  obtain ⟨C,hC,h⟩ := derivative_decay W
  exact ⟨16 * C, by positivity, step_of_decay h⟩

theorem positive_summable (W : 𝓢(ℝ, ℂ)) {H : ℝ} (hH : 0 < H)
    {ω : ℕ → ℂ} (hω : ∀ i, ‖ω i‖ ≤ 1) :
    Summable fun j : ℕ => ω (j + 1) * sample W H j := by
  have hg : Summable (fun j : ℕ => sample W H j) := by
    have hh := (Smooth.summable_scaled W hH.ne').comp_injective
      (show Function.Injective (fun j : ℕ => (j : ℤ) + 1) by intro i j he; dsimp only at he; omega)
    simpa only [sample, Function.comp_def, Int.cast_add, Int.cast_one, Int.cast_natCast] using hh
  refine Summable.of_norm_bounded hg.norm fun j => ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hω _) (norm_nonneg _)).trans_eq (one_mul _)

theorem abel_identity (W : 𝓢(ℝ, ℂ)) (H : ℝ) (ω : ℕ → ℂ) (n : ℕ) :
    (∑ j ∈ range n, step W H j * partialSum ω j) =
    (∑ j ∈ range n, ω (j + 1) * sample W H j) -
       sample W H n * ∑ j ∈ range n, ω (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, partialSum, sum_range_succ (fun j => ω (j + 1)),
      sum_range_succ _ n, step]
    ring

theorem boundary_zero (W : 𝓢(ℝ, ℂ)) {H : ℝ} (hH : 0 < H)
    {ω : ℕ → ℂ} (hω : ∀ i, ‖ω i‖ ≤ 1) :
    Tendsto (fun n : ℕ => sample W H n * ∑ j ∈ range n, ω (j + 1)) atTop (𝓝 0) := by
  let C := (SchwartzMap.seminorm ℝ 2 0) W * H ^ 2
  have ht : Tendsto (fun n : ℕ => C / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm (fun n => ?_) ht
  have hv : ‖∑ j ∈ range n, ω (j + 1)‖ ≤ (n : ℝ) + 1 := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => hω (j + 1))).trans ?_)
    simp
  have h := W.norm_pow_mul_le_seminorm ℝ 2 (((n : ℝ) + 1) / H)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  rw [norm_mul]
  apply (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
  unfold sample C
  field_simp at h ⊢
  linarith

theorem tendsto_abel (W : 𝓢(ℝ, ℂ)) {H : ℝ} (hH : 0 < H)
    {ω : ℕ → ℂ} (hω : ∀ i, ‖ω i‖ ≤ 1) :
    Tendsto (fun n : ℕ => ∑ j ∈ range n, step W H j * partialSum ω j)
      atTop (𝓝 (positive W H ω)) := by
  simpa only [abel_identity, sub_zero, positive] using
    ((positive_summable W hH hω).tendsto_sum_tsum_nat.sub (boundary_zero W hH hω))

end
end Paired
end PrimeVariance
