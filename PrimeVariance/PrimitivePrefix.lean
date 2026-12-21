/- Adapted from AffineGRH/Lib/Analytic/PolyaVinogradov.lean, Apache 2.0.
   Restricted to primitive characters. The Gauss norm now comes from
   Mathlib directly, with no import of the analytic project. See NOTICE. -/
module

public import PrimeVariance.Gauss
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The primitive Pólya–Vinogradov inequality -/

open Complex Finset DirichletCharacter Real ZMod ArithmeticFunction Moebius NeZero Nat

namespace PrimeVariance.Vaughan
@[expose] public section

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The chord from `1` to the root of unity `stdAddChar k = exp (2 π i x)`, where `x = k / q` lies
in `[0, 1]`, has length at least `4 x (1 - x)`. -/
lemma four_mul_le_norm_stdAddChar_sub_one {k : ZMod q} {x : ℝ} (hx : (k.val : ℝ) = q * x)
    (hx_nonneg : 0 ≤ x) (hx_le : x ≤ 1) : 4 * (x * (1 - x)) ≤ ‖stdAddChar k - 1‖ := by
  -- With `y = π x / 2` the chord has length `2 sin (2 y) = 4 sin y cos y`, where `sin y ≥ x` and
  -- `cos y ≥ 1 - x` by concavity.
  have h_sin : x ≤ Real.sin (π / 2 * x) := le_sin_mul hx_nonneg hx_le
  have h_cos : 1 - x ≤ Real.cos (π / 2 * x) := by
    simpa [field] using
      one_sub_mul_le_cos (by positivity) (mul_le_of_le_one_right pi_div_two_pos.le hx_le)
  have h_angle : 2 * π * (q * x / q) / 2 = 2 * (π / 2 * x) := by field [NeZero.ne]
  calc 4 * (x * (1 - x))
      ≤ 4 * (Real.sin (π / 2 * x) * Real.cos (π / 2 * x)) := by nlinarith
    _ = 2 * Real.sin (2 * (π / 2 * x)) := by linear_combination -2 * Real.sin_two_mul (π / 2 * x)
    _ ≤ ‖stdAddChar k - 1‖ := by
        rw [stdAddChar_apply, toCircle_eq_circleExp, Circle.coe_exp, mul_comm _ I, hx,
          norm_exp_I_mul_ofReal_sub_one, h_angle]
        exact le_norm_self _

/-- For `k ≠ 0` in `ZMod q`, the sum of the powers `1, …, X` of the root of unity
`stdAddChar k = exp (2 π i k / q)` has absolute value at most `q / 2 · (1 / k + 1 / (q - k))`,
where `k` is read as its representative `k.val` in `[1, q - 1]`. -/
lemma norm_sum_stdAddChar_pow_le {k : ZMod q} (hk : k ≠ 0) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, stdAddChar k ^ v‖ ≤
      q / 2 * ((k.val : ℝ)⁻¹ + ((q - k.val : ℕ) : ℝ)⁻¹) := by
  have hq_pos : (0 : ℝ) < q := mod_cast NeZero.pos q
  let x : ℝ := k.val / q
  have hx : (k.val : ℝ) = q * x := (mul_div_cancel₀ _ hq_pos.ne').symm
  have hx_pos : 0 < x := div_pos (mod_cast val_pos.mpr hk) hq_pos
  have hx_lt : x < 1 := (div_lt_one hq_pos).mpr (mod_cast k.val_lt)
  have h_sub_pos : 0 < 1 - x := sub_pos.mpr hx_lt
  have h_ne : stdAddChar k ≠ 1 := by simpa using injective_stdAddChar.ne hk
  calc ‖∑ v ∈ Ioc 0 X, stdAddChar k ^ v‖
      = ‖stdAddChar k ^ (X + 1) - stdAddChar k ^ 1‖ / ‖stdAddChar k - 1‖ := by
        rw [← Ico_add_one_add_one_eq_Ioc, zero_add, geom_sum_Ico h_ne (Nat.le_add_left 1 X),
          norm_div]
    _ ≤ (1 + 1) / (4 * (x * (1 - x))) := by
        grw [norm_sub_le, ← four_mul_le_norm_stdAddChar_sub_one hx hx_pos.le hx_lt.le]
        simp [norm_pow, AddChar.norm_apply]
    _ = q / 2 * ((k.val : ℝ)⁻¹ + ((q - k.val : ℕ) : ℝ)⁻¹) := by
        rw [Nat.cast_sub (val_le k), hx]
        field_simp
        ring

/-- The Pólya–Vinogradov inequality for a primitive Dirichlet character `χ` of modulus `q ≠ 1`:
`|∑_{1 ≤ v ≤ X} χ v| ≤ √q (1 + log q)` for all `X`. -/
lemma norm_sum_le_of_isPrimitive (hχ : χ.IsPrimitive) (hq : q ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ √q * (1 + Real.log q) := by
  -- Fourier inversion; the Fourier coefficients of `χ` are `χ⁻¹ (-k)` times the Gauss sum.
  have h_expand : ∑ v ∈ Ioc 0 X, χ v = (q : ℂ)⁻¹ * ∑ k : ZMod q,
      (∑ v ∈ Ioc 0 X, stdAddChar k ^ v) * (χ⁻¹ (-k) * gaussSum χ stdAddChar) := by
    conv_lhs => rw [← dft.symm_apply_apply χ]
    simp_rw [invDFT_apply, ← nsmul_eq_mul', AddChar.map_nsmul_eq_pow, ← smul_sum,
      sum_comm (s := Ioc 0 X), ← sum_smul, hχ.fourierTransform_eq_inv_mul_gaussSum, smul_eq_mul]
  -- The term `k = 0` vanishes, and the bounds `f k` of the others add up to twice a harmonic sum
  -- (the terms `0⁻¹ = 0` do no harm).
  let f (n : ℕ) : ℝ := √q * q / 2 * ((n : ℝ)⁻¹ + ((q - n : ℕ) : ℝ)⁻¹)
  have h_term (k : ZMod q) (hk : k ∈ univ.erase 0) :
      ‖(∑ v ∈ Ioc 0 X, stdAddChar k ^ v) * (χ⁻¹ (-k) * gaussSum χ stdAddChar)‖ ≤ f k.val := by
    grw [norm_mul, norm_mul, norm_le_one, norm_gaussSum_stdAddChar hχ,
      norm_sum_stdAddChar_pow_le (ne_of_mem_erase hk)]
    exact le_of_eq (by ring)
  have h_subset : ((univ : Finset (ZMod q)).erase 0).image ZMod.val ⊆ range (q + 1) :=
    image_subset_iff.mpr fun k _ ↦ mem_range.mpr (Nat.lt_succ_of_lt k.val_lt)
  have h_harmonic : ∑ n ∈ range (q + 1), (n : ℝ)⁻¹ = harmonic q := by
    simp [harmonic, sum_range_succ']
  calc ‖∑ v ∈ Ioc 0 X, χ v‖
      ≤ (q : ℝ)⁻¹ * ∑ k ∈ (univ : Finset (ZMod q)).erase 0, f k.val := by
        grw [h_expand, ← sum_erase _ (a := 0) (by simp [map_zero' χ⁻¹ hq]), norm_mul,
          norm_sum_le_of_le _ h_term]
        simp
    _ ≤ (q : ℝ)⁻¹ * ∑ n ∈ range (q + 1), f n := by
        rw [← sum_image (val_injective q).injOn]
        gcongr
    _ = √q * harmonic q := by
        rw [← mul_sum, sum_add_distrib, sum_flip fun n : ℕ ↦ (n : ℝ)⁻¹, h_harmonic]
        field [NeZero.ne]
    _ ≤ √q * (1 + Real.log q) := by grw [harmonic_le_one_add_log]

end
end PrimeVariance.Vaughan
