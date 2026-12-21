module

public import PrimeVariance.Ramanujan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact Poisson transformation one Ramanujan sum at a time

If d is coprime to the conductor, the transformed frequencies are precisely
the integers coprime to d. This gives the reduced fractions immediately.
-/

open Finset ArithmeticFunction
open scoped FourierTransform SchwartzMap Moebius ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
namespace Smooth
@[expose] public section

variable {q d : ℕ}

def ramTwist (W : 𝓢(ℝ, ℂ)) (X : ℝ) (d : ℕ) (χ : DC q) : ℂ :=
  ∑' n : ℤ, ramanujan d n * (χ n * W (n / X))

def reduced (W : 𝓢(ℝ, ℂ)) (H : ℝ) (d : ℕ) (χ : DC q) : ℂ :=
  ∑' n : ℤ, if n.natAbs.Coprime d then χ n * W (n / H) else 0

theorem multiples_character (W : 𝓢(ℝ, ℂ)) (X : ℝ) (b : ℕ) (χ : DC q) :
    (∑' k : ℤ, χ (((b : ℤ) * k : ℤ) : ZMod q) * W ((((b : ℤ) * k : ℤ) : ℝ) / X)) =
      χ b * twisted W (X / b) χ := by
  rw [twisted, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [Int.cast_mul, Int.cast_natCast, map_mul, Int.cast_mul, Int.cast_natCast,
    mul_assoc, div_div_eq_mul_div, mul_comm (k : ℝ)]

theorem ramTwist_expansion (W : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) (d : ℕ) (χ : DC q) :
    ramTwist W X d χ = ∑ h ∈ d.divisors,
      (h : ℂ) * moebius (d / h) * (χ h * twisted W (X / h) χ) := by
  rw [ramTwist]
  have h := tsum_divisor_filter d (fun h => (h : ℂ) * moebius (d / h))
    _ (summable_character W hX.ne' χ)
  simpa only [ramanujan, multiples_character] using h

theorem reduced_expansion (W : 𝓢(ℝ, ℂ)) {H : ℝ} (hH : 0 < H) (hd : d ≠ 0) (χ : DC q) :
    reduced W H d χ = ∑ b ∈ d.divisors,
      (moebius b : ℂ) * (χ b * twisted W (H / b) χ) := by
  simpa only [reduced, multiples_character] using
    tsum_coprime hd _ (summable_character W hH.ne' χ)

theorem ramTwist_split {a : ℕ} (W : 𝓢(ℝ, ℂ)) (X : ℝ) (χ : DC q)
    (ha : a ≠ 0) (hd : d ≠ 0) (had : a.Coprime d) (haq : a ∣ q) :
    ramTwist W X (a * d) χ = (moebius a : ℂ) * ramTwist W X d χ := by
  rw [ramTwist, ramTwist, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  linear_combination W (n / X) * char_ramanujan_split χ ha hd had haq n

theorem char_cancel_div (χ : DC q) (hc : d.Coprime q) {h : ℕ} (hh : h ∣ d) :
    χ d * χ⁻¹ (d / h : ℕ) = χ h := by
  have hb : (d / h).Coprime q := Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hh) hc
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hb
  have he : χ d = χ h * χ (d / h : ℕ) := by
    rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hh]
  rw [he, mul_assoc, ← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hu, mul_one]

/-- Poisson and Möbius inversion, with no truncation of the Fourier series. -/
theorem poisson_ramTwist [NeZero q] (W : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X)
    {χ : DC q} (hχ : χ.IsPrimitive) (hd : d ≠ 0) (hc : d.Coprime q) :
    ramTwist W X d χ =
      ((X / q : ℝ) : ℂ) * gaussSum χ ZMod.stdAddChar * χ d *
        reduced (𝓕 W) (d / (X / q)) d χ⁻¹ := by
  have hp := NeZero.pos q
  have hd0 := Nat.pos_of_ne_zero hd
  rw [ramTwist_expansion W hX, reduced_expansion _ (by positivity) hd,
    ← Nat.sum_div_divisors d (fun b => (moebius b : ℂ) *
      (χ⁻¹ b * twisted (𝓕 W) ((d / (X / q)) / b) χ⁻¹)), mul_sum]
  refine sum_congr rfl fun h hh => ?_
  have h0 := Nat.pos_of_mem_divisors hh
  have hh' := Nat.dvd_of_mem_divisors hh
  have hb := Nat.pos_of_ne_zero (show d / h ≠ 0 from (Nat.div_pos (Nat.le_of_dvd hd0 hh') h0).ne')
  have he : (d / (X / q) : ℝ) / ((d / h : ℕ) : ℝ) = q / (X / h) := by
    have hu : (h : ℝ) * ((d / h : ℕ) : ℝ) = d := by exact_mod_cast Nat.mul_div_cancel' hh'
    field_simp
    linarith
  rw [poisson_character _ (by positivity) hχ, he]
  have hv : (h : ℂ) * (↑(X / h / q) : ℂ) = (↑(X / q) : ℂ) := by
    push_cast
    field_simp
  calc
    _ = (h : ℂ) * (↑(X / h / q) : ℂ) * gaussSum χ ZMod.stdAddChar * χ h *
        (moebius (d / h) : ℂ) * twisted (𝓕 W) (q / (X / h)) χ⁻¹ := by ring
    _ = _ := by rw [hv, ← char_cancel_div χ hc hh']; ring

end
end Smooth
end PrimeVariance
