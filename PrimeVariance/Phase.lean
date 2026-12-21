module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The standard additive phase and finite Fourier orthogonality -/

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace PrimeVariance
@[expose] public section

def phase (x : ℝ) : ℂ := Complex.exp (x * (2 * Real.pi * Complex.I))

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  rw [phase, phase, phase, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_ofReal (x : ℝ) : phase x = Complex.exp (↑(x * (2 * Real.pi)) * Complex.I) := by
  simp only [phase, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc]

@[simp] theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase_ofReal, Complex.norm_exp_ofReal_mul_I]

@[simp] theorem phase_neg (x : ℝ) : phase (-x) = conj (phase x) := by
  rw [phase, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
  exact Complex.inv_eq_conj (phase_norm x)

theorem phase_sub (x y : ℝ) : phase (x - y) = phase x * conj (phase y) := by
  rw [sub_eq_add_neg, phase_add, phase_neg]

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_nat_mul (m : ℕ) (x : ℝ) : phase (m * x) = phase x ^ m := by
  rw [phase, phase, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_natCast_mul]

theorem phase_eq_one {x : ℝ} : phase x = 1 ↔ ∃ k : ℤ, x = k := by
  rw [phase, Complex.exp_eq_one_iff]
  have h : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  simp only [mul_left_inj' h, ← Complex.ofReal_intCast, Complex.ofReal_inj]

theorem phase_std {q : ℕ} [NeZero q] (a : ℤ) :
    ZMod.stdAddChar (a : ZMod q) = phase (a / (q : ℝ)) := by
  rw [ZMod.stdAddChar_coe, phase, Complex.ofReal_div, Complex.ofReal_intCast,
    Complex.ofReal_natCast]
  ring_nf

theorem phase_re_half {x : ℝ} (h : 0 ≤ x) (h' : 6 * x ≤ 1) : 1 / 2 ≤ (phase x).re := by
  rw [phase_ofReal, Complex.exp_ofReal_mul_I_re, ← Real.cos_pi_div_three]
  have hp := Real.pi_pos
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_right h' hp.le])

/-- Orthogonality on one discrete period, with a real frequency. -/
theorem phase_sum {N : ℕ} {x : ℝ} (hx : ∃ k : ℤ, (N : ℝ) * x = k) :
    ∑ m ∈ range N, phase (m * x) = if phase x = 1 then (N : ℂ) else 0 := by
  simp_rw [phase_nat_mul]
  split_ifs with h
  · simp [h]
  · have hh := phase_eq_one.mpr hx
    rw [phase_nat_mul] at hh
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [geom_sum_mul, hh, sub_self, zero_mul]

theorem phase_orthogonal {ι : Type*} (s : Finset ι) (x : ι → ℝ) (N : ℕ)
    (hgrid : ∀ i ∈ s, ∃ k : ℤ, (N : ℝ) * x i = k)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, ∀ k : ℤ, x i - x j = k → i = j)
    (b : ι → ℂ) :
    (∑ m ∈ range N, ‖∑ i ∈ s, b i * phase (m * x i)‖ ^ 2) =
      N * ∑ i ∈ s, ‖b i‖ ^ 2 := by
  have pair (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      ∑ m ∈ range N, phase (m * x i) * conj (phase (m * x j)) =
        if i = j then (N : ℂ) else 0 := by
    obtain ⟨k, hk⟩ := hgrid i hi
    obtain ⟨l, hl⟩ := hgrid j hj
    have hg : ∃ n : ℤ, (N : ℝ) * (x i - x j) = n :=
      ⟨k - l, by rw [mul_sub, hk, hl, Int.cast_sub]⟩
    simp_rw [← phase_sub, ← mul_sub, phase_sum hg]
    have he : phase (x i - x j) = 1 ↔ i = j := by
      rw [phase_eq_one]
      exact ⟨fun ⟨z,hz⟩ => hsep i hi j hj z hz, by rintro rfl; exact ⟨0, by simp⟩⟩
    simp only [he]
  apply Complex.ofReal_injective
  have hs (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  rw [Complex.ofReal_sum, mul_sum, Complex.ofReal_sum]
  simp only [hs, map_sum, map_mul, sum_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  calc
    _ = ∑ j ∈ s, b i * conj (b j) * (if i = j then (N : ℂ) else 0) := by
      refine sum_congr rfl fun j hj => ?_
      rw [← pair i hi j hj, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [mul_ite, mul_zero, sum_ite_eq, hi, ite_true, Complex.mul_conj']
      rw [mul_comm]

end
end PrimeVariance
