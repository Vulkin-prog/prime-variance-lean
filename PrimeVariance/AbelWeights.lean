module

public import PrimeVariance.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common envelope for partial summation at different scales -/

open Finset
noncomputable section
namespace PrimeVariance
namespace Paired
@[expose] public section

/-- Dimensionless prefix length, shifted so that it is at least one. -/
def ratio (R : ℝ) (j : ℕ) : ℝ := 1 + ((j : ℝ) + 1) / R

def weight (R : ℝ) (j : ℕ) : ℝ := 1 / (R * ratio R j ^ 2)

variable {R : ℝ}

theorem ratio_ge (hR : 0 < R) (j : ℕ) : 1 ≤ ratio R j := by
  unfold ratio
  exact le_add_of_nonneg_right (by positivity)

theorem weight_pos (hR : 0 < R) (j : ℕ) : 0 < weight R j := by
  have hp := ratio_ge hR j
  unfold weight
  positivity

theorem ratio_length (hR : 0 < R) (j : ℕ) : (j : ℝ) + 1 ≤ R * ratio R j := by
  rw [ratio, mul_add, mul_one, mul_div_cancel₀ _ hR.ne']
  exact le_add_of_nonneg_left hR.le

theorem sum_weight_le (hR : 0 < R) (n : ℕ) : ∑ j ∈ range n, weight R j ≤ 1 := by
  let f (j : ℕ) := R / (R + (j : ℝ))
  have h (j : ℕ) : weight R j ≤ f j - f (j + 1) := by
    have h₀ : 0 < R + (j : ℝ) := by positivity
    have h₁ : 0 < R + (j : ℝ) + 1 := by positivity
    have h₂ : ratio R j = (R + j + 1) / R := by
      unfold ratio
      field_simp
      ring
    simp only [weight, h₂, f, Nat.cast_add, Nat.cast_one, ← add_assoc]
    field_simp
    linarith
  refine (sum_le_sum (fun j _ => h j)).trans ?_
  rw [sum_range_sub', show f 0 = 1 by simp [f, hR.ne']]
  exact sub_le_self _ (by dsimp [f]; positivity)

theorem weighted_sum_sq (hR : 0 < R) (n : ℕ) (g : ℕ → ℂ) :
    ‖∑ j ∈ range n, g j‖ ^ 2 ≤ ∑ j ∈ range n, ‖g j‖ ^ 2 / weight R j := by
  have hw (j : ℕ) := weight_pos hR j
  have h := sum_mul_sq_le_sq_mul_sq (range n) (fun j => Real.sqrt (weight R j))
    (fun j => ‖g j‖ / Real.sqrt (weight R j))
  simp only [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hw _)).ne', div_pow,
    Real.sq_sqrt (hw _).le] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (h.trans ?_)
  have hb : 0 ≤ ∑ j ∈ range n, ‖g j‖ ^ 2 / weight R j :=
    sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (sum_weight_le hR n) hb

theorem weighted_abel (hR : 0 < R) {C : ℝ} (n : ℕ) (f g : ℕ → ℂ)
    (hf : ∀ j, ‖f j‖ ≤ C * weight R j / ratio R j ^ 2) :
    ‖∑ j ∈ range n, f j * g j‖ ^ 2 ≤
      ∑ j ∈ range n, C ^ 2 * weight R j * (‖g j‖ ^ 2 / ratio R j ^ 4) := by
  refine (weighted_sum_sq hR n (fun j => f j * g j)).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, mul_pow]
  have hw := weight_pos hR j
  have hp : 0 < ratio R j := zero_lt_one.trans_le (ratio_ge hR j)
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf j) 2)
      (sq_nonneg ‖g j‖)) hw.le).trans_eq
  field_simp

variable {κ : Type*} {F : Finset κ} {ω : κ → ℕ → ℂ} {D : ℝ}

def partialSum (ω : ℕ → ℂ) (j : ℕ) := ∑ k ∈ range (j + 1), ω (k + 1)

theorem prefix_eq (ω : ℕ → ℂ) (j : ℕ) :
    partialSum ω j = poly (Icc 1 (j + 1)) (fun _ => 1) ω := by
  simp only [partialSum, poly, one_mul]
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [add_comm]

theorem prefix_energy (h : PolynomialSieve F ω D) {N : ℝ} (hN : 1 ≤ N)
    {s : Finset ℕ} (hs : Within s N) (z : ℕ → ℂ)
    {δ B X : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hB : 1 ≤ B)
    (hd : ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ B * (n : ℝ) ^ δ)
    (hR : 0 < R) (hX : N * R ≤ X) (j : ℕ) :
    ∑ u ∈ F, ‖poly s z (ω u) * partialSum (ω u) j‖ ^ 2 ≤
      (28 * (N * R) + 16 * D) * (B * X ^ δ * (mass s z * R)) * ratio R j ^ 4 := by
  have hN₀ : 0 < N := by linarith
  have hx : 0 < X := (mul_pos hN₀ hR).trans_le hX
  have hb : 0 < B := by linarith
  have hg := ratio_ge hR j
  have hr : 0 < ratio R j := zero_lt_one.trans_le hg
  have hk : 1 ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; simp
  have ht : Within (Icc 1 (j + 1)) ((j + 1 : ℕ) : ℝ) :=
    fun m hm => ⟨(mem_Icc.mp hm).1, Nat.cast_le.mpr (mem_Icc.mp hm).2⟩
  have hl : ((j + 1 : ℕ) : ℝ) ≤ R * ratio R j := by simpa using ratio_length hR j
  have hcost (k : ℕ) (hk0 : 0 < k) (hle : (k : ℝ) ≤ N * ((j + 1 : ℕ) : ℝ)) :
      (k.divisors.card : ℝ) ≤ B * X ^ δ * ratio R j := by
    have hu : (k : ℝ) ≤ X * ratio R j := by
      refine hle.trans ((mul_le_mul_of_nonneg_left hl hN₀.le).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hX hr.le
    refine (hd k hk0.ne').trans ?_
    rw [mul_assoc B]
    apply mul_le_mul_of_nonneg_left _ hb.le
    refine (Real.rpow_le_rpow (by positivity) hu hδ.le).trans ?_
    rw [Real.mul_rpow hx.le hr.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hg hδ₁) (by positivity)
  have he := h.product hN hk hs ht z (fun _ => 1) hcost
  have hm : mass (Icc 1 (j + 1)) (fun _ => 1) = ((j + 1 : ℕ) : ℝ) := by
    simp [mass, Nat.card_Icc]
  rw [hm] at he
  simp_rw [prefix_eq]
  refine he.trans ?_
  have hnn := h.nonneg
  have hz := mass_nonneg s z
  have h₁ : 28 * (N * ((j + 1 : ℕ) : ℝ)) + 16 * D ≤
      (28 * (N * R) + 16 * D) * ratio R j := by
    nlinarith [mul_le_mul_of_nonneg_left hl hN₀.le, mul_le_mul_of_nonneg_left hg hnn]
  calc
    _ ≤ ((28 * (N * R) + 16 * D) * ratio R j) *
        (B * X ^ δ * ratio R j * (mass s z * (R * ratio R j))) := by
      exact mul_le_mul h₁ (by gcongr) (by positivity) (by positivity)
    _ = (28 * (N * R) + 16 * D) * (B * X ^ δ * (mass s z * R)) * ratio R j ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg (by decide)) (by positivity)

/-- A simultaneous estimate for a different multiplier in each row. -/
theorem finite_abel (h : PolynomialSieve F ω D) {N : ℝ} (hN : 1 ≤ N)
    {s : Finset ℕ} (hs : Within s N) (z : ℕ → ℂ)
    {δ B X : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hB : 1 ≤ B)
    (hd : ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ B * (n : ℝ) ^ δ)
    (hR : 0 < R) (hX : N * R ≤ X) {C : ℝ} (f : κ → ℕ → ℂ)
    (hf : ∀ u ∈ F, ∀ j, ‖f u j‖ ≤ C * weight R j / ratio R j ^ 2)
    (n : ℕ) :
    ∑ u ∈ F, ‖∑ j ∈ range n, f u j * (poly s z (ω u) * partialSum (ω u) j)‖ ^ 2 ≤
      C ^ 2 * ((28 * (N * R) + 16 * D) * (B * X ^ δ * (mass s z * R))) := by
  let V := (28 * (N * R) + 16 * D) * (B * X ^ δ * (mass s z * R))
  refine (sum_le_sum (fun u hu => weighted_abel hR n (f u) _ (hf u hu))).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ range n, C ^ 2 * weight R j * V := by
      refine sum_le_sum fun j _ => ?_
      rw [← mul_sum, ← sum_div]
      have hp := weight_pos hR j
      have hr : 0 < ratio R j := zero_lt_one.trans_le (ratio_ge hR j)
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mpr
        (prefix_energy h hN hs z hδ hδ₁ hB hd hR hX j)) (by positivity)
    _ ≤ C ^ 2 * V := by
      rw [← sum_mul, ← mul_sum]
      have hv : 0 ≤ V := by
        have hn : 0 < N := by linarith
        have hD := h.nonneg
        have hx := (mul_pos hn hR).trans_le hX
        have hb : 0 < B := by linarith
        have hz := mass_nonneg s z
        unfold V
        positivity
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (sum_weight_le hR n) (sq_nonneg _)).trans_eq (mul_one _)) hv

end
end Paired
end PrimeVariance
