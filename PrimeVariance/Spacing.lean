module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spacing on three sides of a rectangle

A ray through (a,b), with b positive, meets the boundary of the upper
half of the unit square at (a,b)/max(|a|,b). Give these three sides the
coordinate running from -2 to 2 with zero at the midpoint of the top.
The determinant of two normalised vectors is bounded in absolute value
by the distance of these coordinates. This treats both signs together.
-/

open Finset
noncomputable section
namespace PrimeVariance
namespace Spacing
@[expose] public section

def radius (a b : ℝ) : ℝ := max |a| b

def coord (a b : ℝ) : ℝ :=
  if |a| ≤ b then a / b else if 0 ≤ a then 2 - b / a else -2 - b / a

variable {a b c d : ℝ}

theorem radius_pos (a : ℝ) (hb : 0 < b) : 0 < radius a b := hb.trans_le (le_max_right _ _)
theorem right (a b : ℝ) : a ≤ radius a b := (le_abs_self a).trans (le_max_left _ _)
theorem left (a b : ℝ) : -a ≤ radius a b := (neg_le_abs a).trans (le_max_left _ _)
theorem top (a b : ℝ) : b ≤ radius a b := le_max_right _ _

theorem sides (a : ℝ) (hb : 0 < b) :
    (-a = radius a b ∧ coord a b * radius a b = -2 * radius a b + b) ∨
    (b = radius a b ∧ coord a b * radius a b = a) ∨
    (a = radius a b ∧ coord a b * radius a b = 2 * radius a b - b) := by
  by_cases h : |a| ≤ b
  · right; left
    simp [coord, radius, h, hb.ne']
  have ht := lt_of_not_ge h
  by_cases ha : 0 ≤ a
  · right; right
    have ha' : 0 < a := hb.trans (by rwa [abs_of_nonneg ha] at ht)
    rw [radius, max_eq_left ht.le, abs_of_nonneg ha, coord, ite_eq_right h, ite_eq_left ha,
      sub_mul, div_mul_cancel₀ _ ha'.ne']
    exact ⟨rfl, rfl⟩
  · left
    have ha' := lt_of_not_ge ha
    rw [radius, max_eq_left ht.le, abs_of_neg ha', coord, ite_eq_right h, ite_eq_right ha]
    refine ⟨rfl, ?_⟩
    rw [sub_mul, mul_neg (b / a), div_mul_cancel₀ _ ha'.ne, sub_neg_eq_add]

theorem coord_range (a : ℝ) (hb : 0 < b) : -2 ≤ coord a b ∧ coord a b ≤ 2 := by
  have hp := radius_pos a hb
  have hr := right a b
  have hl := left a b
  have ht := top a b
  rcases sides a hb with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;>
    constructor <;> apply (mul_le_mul_iff_left₀ hp).mp <;> linarith

private theorem det_le (hb : 0 < b) (hd : 0 < d) :
    a * d - b * c ≤ radius a b * radius c d * |coord a b - coord c d| := by
  let m := radius a b
  let n := radius c d
  have hm : 0 < m := radius_pos a hb
  have hn : 0 < n := radius_pos c hd
  have h1 : 0 ≤ m - a := sub_nonneg.mpr (right a b)
  have h2 : 0 ≤ m + a := by dsimp [m]; linarith [left a b]
  have h3 : 0 ≤ m - b := sub_nonneg.mpr (top a b)
  have k1 : 0 ≤ n - c := sub_nonneg.mpr (right c d)
  have k2 : 0 ≤ n + c := by dsimp [n]; linarith [left c d]
  have k3 : 0 ≤ n - d := sub_nonneg.mpr (top c d)
  have ha := mul_le_mul_of_nonneg_left (le_abs_self (coord a b - coord c d))
    (mul_pos hm hn).le
  have h0 := mul_nonneg (mul_pos hm hn).le (abs_nonneg (coord a b - coord c d))
  rcases sides a hb with ⟨e,h⟩ | ⟨e,h⟩ | ⟨e,h⟩ <;>
    rcases sides c hd with ⟨f,k⟩ | ⟨f,k⟩ | ⟨f,k⟩ <;>
    have H := congrArg (· * n) h <;> have K := congrArg (m * ·) k
  · linarith [congrArg (· * d) e, congrArg (b * ·) f]
  · linarith [congrArg (· * d) e, congrArg (m * ·) f, mul_nonneg h3 hn.le,
      mul_nonneg hb.le k2]
  · linarith [congrArg (· * d) e, congrArg (b * ·) f, mul_pos hm hd, mul_pos hb hn]
  · linarith [congrArg (b * ·) f, congrArg (· * n) e, mul_nonneg h2 k3]
  · linarith [congrArg (· * c) e, congrArg (a * ·) f]
  · linarith [congrArg (b * ·) f, congrArg (· * d) e, mul_nonneg h1 hd.le,
      mul_nonneg hb.le k3]
  · linarith [congrArg (· * d) e, congrArg (b * ·) f, mul_nonneg h3 hn.le,
      mul_nonneg hm.le k3]
  · linarith [congrArg (· * d) e, congrArg (m * ·) f, mul_nonneg h3 k1]
  · linarith [congrArg (· * d) e, congrArg (b * ·) f]

theorem det_abs_le (hb : 0 < b) (hd : 0 < d) :
    |a * d - b * c| ≤ radius a b * radius c d * |coord a b - coord c d| := by
  refine abs_le.mpr ⟨?_, det_le hb hd⟩
  have h := det_le (a := c) (c := a) hd hb
  rw [abs_sub_comm, mul_comm (radius c d)] at h
  linarith

/-- A packing bound which keeps the initial 1 separate from the error. -/
theorem packing {ι : Type*} (s : Finset ι) (x : ι → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hx : ∀ i ∈ s, -2 ≤ x i ∧ x i ≤ 2)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ K * |x i - x j|) :
    (s.card : ℝ) ≤ 1 + 4 * K := by
  let f (i : ι) := K * (x i + 2)
  have hlo (i : ι) (hi : i ∈ s) : 0 ≤ f i :=
    mul_nonneg hK (by linarith [(hx i hi).1])
  have hcard : s.card ≤ (range (⌊4 * K⌋₊ + 1)).card := by
    refine card_le_card_of_injOn (fun i => ⌊f i⌋₊) ?_ ?_
    · intro i hi
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.floor_mono (by
        dsimp [f]
        nlinarith [(hx i hi).2]))
    · intro i hi j hj h
      dsimp only at h
      by_contra hn
      have hh := hsep i hi j hj hn
      rw [← abs_of_nonneg hK, ← abs_mul, show K * (x i - x j) = f i - f j by
        dsimp [f]; ring] at hh
      refine hh.not_gt (abs_lt.mpr ⟨?_, ?_⟩)
      · have hb := Nat.lt_floor_add_one (f j)
        rw [← h] at hb
        linarith [Nat.floor_le (hlo i hi)]
      · have hb := Nat.lt_floor_add_one (f i)
        rw [h] at hb
        linarith [Nat.floor_le (hlo j hj)]
  rw [card_range] at hcard
  have hc : (s.card : ℝ) ≤ ⌊4 * K⌋₊ + (1 : ℝ) := by exact_mod_cast hcard
  linarith [Nat.floor_le (show 0 ≤ 4 * K by positivity)]

/-- An abstract form for signed numerators. No hypothesis that U*J ≤ q is needed. -/
theorem rectangle {ι : Type*} (s : Finset ι) (a b : ι → ℝ) {U J r : ℝ}
    (hu : 0 < U) (hj : 0 < J) (hr : 0 < r)
    (ha : ∀ i ∈ s, |a i| ≤ U) (hb : ∀ i ∈ s, 0 < b i ∧ b i ≤ J)
    (hd : ∀ i ∈ s, ∀ k ∈ s, i ≠ k → r ≤ |a i * b k - b i * a k|) :
    (s.card : ℝ) ≤ 1 + 4 * (U * J / r) := by
  have hradius (i : ι) (hi : i ∈ s) : radius (a i * J) (b i * U) ≤ U * J := by
    rw [radius, max_le_iff, abs_mul, abs_of_pos hj]
    exact ⟨mul_le_mul_of_nonneg_right (ha i hi) hj.le,
      (mul_le_mul_of_nonneg_right (hb i hi).2 hu.le).trans_eq (mul_comm _ _)⟩
  refine packing s (fun i => coord (a i * J) (b i * U)) (by positivity)
    (fun i hi => coord_range _ (mul_pos (hb i hi).1 hu)) ?_
  intro i hi k hk hne
  have h := det_abs_le (a := a i * J) (c := a k * J)
    (mul_pos (hb i hi).1 hu) (mul_pos (hb k hk).1 hu)
  rw [show a i * J * (b k * U) - b i * U * (a k * J) =
        U * J * (a i * b k - b i * a k) by ring, abs_mul, abs_of_pos (mul_pos hu hj)] at h
  have hc := mul_le_mul (hradius i hi) (hradius k hk)
    (radius_pos _ (mul_pos (hb k hk).1 hu)).le (mul_pos hu hj).le
  have ht := (mul_le_mul_of_nonneg_left (hd i hi k hk hne) (mul_pos hu hj).le).trans
    (h.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _)))
  rw [mul_assoc (U * J) (U * J)] at ht
  have ht' := (mul_le_mul_iff_right₀ (mul_pos hu hj)).mp ht
  rw [div_mul_eq_mul_div, le_div_iff₀ hr, one_mul]
  exact ht'

end
end Spacing
end PrimeVariance
