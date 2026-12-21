module

public import PrimeVariance.Diagonal
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An absolute bound beyond the frequency rectangle -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Cost

/-- A bound for the terms discarded by a finite truncation. -/
theorem truncate_le {ι : Type*} (s : Finset ι) {f : ι → ℂ} (hf : Summable f)
    {g : ι → ℝ} (hg : Summable g) (hg₀ : ∀ i, 0 ≤ g i)
    (h : ∀ i ∉ s, ‖f i‖ ≤ g i) :
    ‖(∑' i, f i) - ∑ i ∈ s, f i‖ ≤ ∑' i, g i := by
  let k := (s : Set ι).indicator f
  have hk : Summable k := hf.indicator _
  have he : ∑' i, k i = ∑ i ∈ s, f i := by
    rw [tsum_eq_sum (s := s) (fun i hi => Set.indicator_of_notMem hi _)]
    exact sum_congr rfl fun i hi => Set.indicator_of_mem hi _
  rw [← he, ← hf.tsum_sub hk]
  refine (norm_tsum_le_tsum_norm (hf.sub hk).norm).trans
    ((hf.sub hk).norm.tsum_le_tsum ?_ hg)
  intro i
  by_cases hi : i ∈ s
  · simpa [k, hi] using hg₀ i
  · simpa [k, hi] using h i hi

theorem mode_le {q : ℕ} (W : 𝓢(ℝ, ℂ)) (Y : ℝ) (χ : DC q) (d j : ℕ) :
    ‖Smooth.mode W Y χ d j‖ ≤ ‖W (j * Y / d)‖ := by
  unfold Smooth.mode
  split
  · rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (χ.norm_le_one _))
  · rw [norm_zero]; exact norm_nonneg _

/-- Rapid decay at a point v ≥ D, saving two powers for absolute summation. -/
theorem rapid (W : 𝓢(ℝ, ℂ)) (k : ℕ) {D v : ℝ} (hD : 0 < D) (hv : D ≤ v) :
    ‖W v‖ ≤ SchwartzMap.seminorm ℝ (k + 2) 0 W / D ^ k / v ^ 2 := by
  have hv₀ := hD.trans_le hv
  have h := W.norm_pow_mul_le_seminorm ℝ (k + 2) v
  rw [Real.norm_eq_abs, abs_of_pos hv₀, pow_add] at h
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  calc
    _ = D ^ k * v ^ 2 * ‖W v‖ := by ring
    _ ≤ _ := le_trans (by gcongr) h

def tailConstant (W : 𝓢(ℝ, ℂ)) (k : ℕ) : ℝ :=
  SchwartzMap.seminorm ℝ (k + 2) 0 W * ∑' j : ℕ, ((j : ℝ) ^ 2)⁻¹

theorem tailConstant_nonneg (W : 𝓢(ℝ, ℂ)) (k : ℕ) : 0 ≤ tailConstant W k :=
  mul_nonneg (apply_nonneg _ _) (tsum_nonneg fun _ => by positivity)

variable {s : Finset ℕ} {d q : ℕ} {Y D J X P : ℝ}

/-- The bound is uniform in the character and denominator below P. -/
theorem row_tail (W : 𝓢(ℝ, ℂ)) (k : ℕ) (χ : DC q)
    (hd : 0 < d) (hdP : (d : ℝ) ≤ P) (hP : P ≤ X)
    (hY : 1 ≤ Y) (hD : 0 < D) (hJ : 0 ≤ J) (hcut : P * D ≤ J * Y) :
    ‖(∑' j, Smooth.mode W Y χ d j) -
      ∑ j ∈ range (⌊J⌋₊+1), Smooth.mode W Y χ d j‖ ≤
      tailConstant W k * X ^ 2 / D ^ k := by
  let A := SchwartzMap.seminorm ℝ (k + 2) 0 W
  have hA : 0 ≤ A := apply_nonneg _ _
  have hY₀ := zero_lt_one.trans_le hY
  have hX := (Nat.cast_pos.mpr hd).trans_le (hdP.trans hP)
  have hg := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left
    (A / D ^ k * X ^ 2)
  apply (truncate_le _ (Smooth.mode_summable W hY₀ χ hd) hg
    (fun j => by positivity) ?_).trans_eq
  · rw [tsum_mul_left, tailConstant]
    unfold A
    ring
  intro j hj
  have hj' := (Nat.floor_lt hJ).mp (Nat.le_of_not_gt (mt mem_range.mpr hj))
  have hj₀ := hJ.trans_lt hj'
  have hv : D ≤ j * Y / d := by
    rw [le_div_iff₀ (by positivity), mul_comm D]
    exact (mul_le_mul_of_nonneg_right hdP hD.le).trans (hcut.trans
      (mul_le_mul_of_nonneg_right hj'.le hY₀.le))
  refine (mode_le W Y χ d j).trans ((rapid W k hD hv).trans ?_)
  rw [show A / D ^ k * X ^ 2 * ((j : ℝ) ^ 2)⁻¹ =
    A / D ^ k / ((j : ℝ) / X) ^ 2 by rw [div_pow, div_div_eq_mul_div, div_eq_mul_inv _ ((j : ℝ) ^ 2)]]
  apply div_le_div_of_nonneg_left (div_nonneg hA (by positivity)) (by positivity)
  have hy : (j : ℝ) ≤ j * Y := le_mul_of_one_le_right hj₀.le hY
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div₀ (by positivity) hy (by positivity) (hdP.trans hP)) _

theorem dual_tail (W : 𝓢(ℝ, ℂ)) (k : ℕ) (χ : DC q)
    (hs : Slice s q P) (hP : P ≤ X)
    (hY : 1 ≤ Y) (hD : 0 < D) (hJ : 0 ≤ J) (hcut : P * D ≤ J * Y) :
    ‖dual s W Y χ - trunc s W Y J χ‖ ≤
      bandMass s * (tailConstant W k * X ^ 2 / D ^ k) := by
  rw [dual, trunc, ← sum_sub_distrib, bandMass, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (sharp_norm_le d)
    (row_tail W k χ (hs.pos d hd) (hs.le d hd) hP hY hD hJ hcut)
    (norm_nonneg _) (by positivity)

theorem tail_sq {K : ℝ} (h : Control X K) (W : 𝓢(ℝ, ℂ)) {k : ℕ} (χ : DC q)
    (hs : Slice s q P) (hP : P ≤ X) (hY : 1 ≤ Y) (hYX : Y ≤ X)
    (hD : 0 < D) (hJ : 0 ≤ J) (hcut : P * D ≤ J * Y)
    (ht : K * tailConstant W (k+1) * X ^ 3 ≤ D ^ k) :
    Y * ‖dual s W Y χ - trunc s W Y J χ‖ ^ 2 ≤ 1 / D ^ 2 := by
  have hX := zero_lt_one.trans_le h.scale
  have hm := h.mass s fun d hd => ⟨hs.pos d hd, (hs.le d hd).trans hP⟩
  have ht' := tailConstant_nonneg W (k+1)
  have he : ‖dual s W Y χ - trunc s W Y J χ‖ ≤ 1 / (D * X) := by
    refine (dual_tail W (k+1) χ hs hP hY hD hJ hcut).trans ?_
    apply (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤
      tailConstant W (k+1) * X ^ 2 / D ^ (k+1))).trans
    rw [pow_succ]
    field_simp
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right ht hD.le
  calc
    _ ≤ X ^ 2 * (1 / (D * X)) ^ 2 := mul_le_mul (hYX.trans (le_self_pow₀ h.scale (by decide)))
        (pow_le_pow_left₀ (norm_nonneg _) he _) (by positivity) (by positivity)
    _ = _ := by field_simp

theorem tail_range (W : 𝓢(ℝ, ℂ)) {L : ℝ} (hL : 0 < L) (δ : ℝ) :
    ∃ k : ℕ, ∀ᶠ X : ℝ in atTop,
      X ^ δ * tailConstant W (k+1) * X ^ 3 ≤ (X ^ L) ^ k := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((δ + 4) / L)
  refine ⟨k, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (tailConstant W (k+1))] with X hX h
  have hX₀ := zero_lt_one.trans_le hX
  calc
    _ ≤ X ^ δ * X * X ^ 3 := by gcongr
    _ = X ^ (δ + 4) := by rw [Real.rpow_add hX₀, Real.rpow_ofNat]; ring
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hX₀.le, mul_comm L]
      exact Real.rpow_le_rpow_of_exponent_le hX ((div_lt_iff₀ hL).mp hk).le


end Cost

end
end PrimeVariance
