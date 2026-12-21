module

public import PrimeVariance.RamanujanTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The test in one primitive parity family -/

open Finset
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
namespace Smooth
@[expose] public section

/-- Combine the signs of the Fourier frequency. -/
def parityPart (σ : Sign) (W : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := W + σ.val • reflect W

@[simp] theorem parityPart_apply (σ : Sign) (W : 𝓢(ℝ, ℂ)) (x : ℝ) :
    parityPart σ W x = W x + σ.val * W (-x) := rfl

theorem parityPart_neg (σ : Sign) (W : 𝓢(ℝ, ℂ)) (x : ℝ) :
    parityPart σ W (-x) = σ.val * parityPart σ W x := by
  cases σ <;> simp [Sign.val, add_comm]

/-- G in §6, defined on the whole line for sampling. -/
def G (σ : Sign) (Φ : 𝓢(ℝ, ℂ)) := parityPart σ (𝓕 Φ)

theorem tsum_split_zero (f : ℤ → ℂ) (h : Summable f) (h0 : f 0 = 0) :
    ∑' n : ℤ, f n = ∑' j : ℕ, (f j + f (-(j : ℤ))) := by
  have h₁ : Summable (fun n : ℕ => f n) := h.comp_injective Nat.cast_injective
  have h₂ : Summable (fun n : ℕ => f (-(n : ℤ))) :=
    h.comp_injective (neg_injective.comp Nat.cast_injective)
  have h₃ : Summable (fun n : ℕ => f (-(n + 1 : ℤ))) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      h₂.comp_injective (show Function.Injective (fun n => n + 1) from add_left_injective 1)
  rw [tsum_of_nat_of_neg_add_one h₁ h₃, h₁.tsum_add h₂, h₂.tsum_eq_zero_add]
  simp only [Nat.cast_zero, neg_zero, h0, zero_add, Nat.cast_add, Nat.cast_one]

variable {q d : ℕ}

/-- One value of the transformed test after removing the Gauss sum. -/
def mode (W : 𝓢(ℝ, ℂ)) (Y : ℝ) (χ : DC q) (d j : ℕ) : ℂ :=
  if 0 < j ∧ j.Coprime (d * q) then
    W (j * Y / d) * (χ d * conj (χ j)) else 0

theorem mode_summable (W : 𝓢(ℝ, ℂ)) {Y : ℝ} (hY : 0 < Y) (χ : DC q)
    (hd : 0 < d) : Summable (mode W Y χ d) := by
  have hh : Summable fun j : ℕ => W (j * Y / d) := by
    have hu := (summable_scaled W (show (d : ℝ) / Y ≠ 0 by positivity)).comp_injective
      (Nat.cast_injective (R := ℤ))
    simpa only [Function.comp_def, Int.cast_natCast, div_div_eq_mul_div] using hu
  refine Summable.of_norm_bounded hh.norm fun j => ?_
  unfold mode
  split_ifs
  · rw [norm_mul, norm_mul, Complex.norm_conj]
    have hn := mul_le_mul (χ.norm_le_one d) (χ.norm_le_one j) (norm_nonneg _) zero_le_one
    exact (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq (by simp)
  · rw [norm_zero]
    exact norm_nonneg _

theorem reduced_parity [NeZero q] (W : 𝓢(ℝ, ℂ)) {Y : ℝ} (hY : 0 < Y)
    {χ : DC q} {σ : Sign} (hp : χ (-1) = σ.val) (hq : q ≠ 1) (hd : 0 < d) :
    χ d * reduced W (d / Y) d χ⁻¹ = ∑' j : ℕ, mode (parityPart σ W) Y χ d j := by
  let f (n : ℤ) := if n.natAbs.Coprime d then χ⁻¹ n * W (n / ((d : ℝ) / Y)) else 0
  have hf : Summable f := by
    refine Summable.of_norm_bounded (summable_character W (show (d : ℝ) / Y ≠ 0 by positivity) χ⁻¹).norm (fun n => ?_)
    unfold f
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have h0 : f 0 = 0 := by simp [f, χ⁻¹.map_zero' hq]
  change χ d * (∑' n, f n) = _
  rw [tsum_split_zero f hf h0, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  by_cases hj : j = 0
  · simp [hj, h0, mode]
  have hj' := Nat.pos_of_ne_zero hj
  have hp' : χ⁻¹ (-1) = σ.val := by
    rw [← char_conj, hp]
    cases σ <;> simp [Sign.val]
  simp only [mode, f, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_natCast, Int.cast_neg,
    div_div_eq_mul_div, Nat.coprime_mul_iff_right, hj', true_and,
    show χ⁻¹ (-(j : ZMod q)) = σ.val * χ⁻¹ j by rw [← neg_one_mul, map_mul, hp']]
  by_cases hc : j.Coprime q
  · simp only [parityPart_apply, char_conj]
    by_cases hjd : j.Coprime d
    · rw [ite_eq_left hjd, ite_eq_left hjd, ite_eq_left (And.intro hjd hc)]
      rw [neg_mul, neg_div]
      ring
    · rw [ite_eq_right hjd, ite_eq_right hjd, ite_eq_right (not_and.mpr (fun x _ => hjd x))]
      ring
  · have hn := χ⁻¹.map_nonunit (mt (ZMod.isUnit_iff_coprime j q).mp hc)
    simp [hc, hn]

theorem ramTwist_parity [NeZero q] (Φ : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X)
    {χ : DC q} {σ : Sign} (hχ : χ ∈ family q σ) (hq : q ≠ 1)
    (hd : 0 < d) (hc : d.Coprime q) :
    ramTwist Φ X d χ = ((X / q : ℝ) : ℂ) * gaussSum χ ZMod.stdAddChar *
      ∑' j : ℕ, mode (G σ Φ) (X / q) χ d j := by
  obtain ⟨hp,hs⟩ := (mem_family χ σ).mp hχ
  have := NeZero.pos q
  rw [poisson_ramTwist Φ hX hp hd.ne' hc, mul_assoc _ (χ d), reduced_parity _ (by positivity) hs hq hd]
  rfl

end
end Smooth
end PrimeVariance
