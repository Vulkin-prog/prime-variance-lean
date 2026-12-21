module

public import PrimeVariance.Gauss
public import PrimeVariance.Schwartz
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Poisson summation with a primitive character -/

open Finset DirichletCharacter
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
namespace Smooth
@[expose] public section

variable {q : ℕ} [NeZero q]

theorem tsum_residue (q : ℕ) [NeZero q] (f : ℤ → ℂ) (hf : Summable f) :
    ∑' n : ℤ, f n = ∑ a : ZMod q, ∑' k : ℤ, f (k * q + a.val) := by
  let e := (Equiv.prodComm (Fin q) ℤ).trans (Int.divModEquiv q).symm
  have he := (e.summable_iff.mpr hf).tsum_prod
  rw [← e.tsum_eq f, show (∑' u, f (e u)) = ∑' a : Fin q, ∑' k, f (e (a,k)) from he,
    tsum_fintype]
  refine Fintype.sum_equiv (ZMod.finEquiv q).toEquiv _ _ fun a => ?_
  have hval : ((ZMod.finEquiv q) a).val = a.val := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => rfl
  apply tsum_congr
  intro k
  change f ((Int.divModEquiv q).symm (k,a)) = f (k * q + ((ZMod.finEquiv q) a).val)
  rw [Int.divModEquiv_symm_apply, hval]

/-- Integer sampling with both signs. -/
def twisted (W : 𝓢(ℝ, ℂ)) (H : ℝ) (χ : DC q) : ℂ :=
  ∑' n : ℤ, χ n * W (n / H)

omit [NeZero q] in
theorem summable_character (W : 𝓢(ℝ, ℂ)) {H : ℝ} (hH : H ≠ 0) (χ : DC q) :
    Summable (fun n : ℤ => χ n * W (n / H)) :=
  summable_twisted W hH (fun n => χ n) fun _ => χ.norm_le_one _

theorem twisted_split (W : 𝓢(ℝ, ℂ)) {H : ℝ} (hH : 0 < H) (χ : DC q) :
    twisted W H χ =
      ∑ a : ZMod q, χ a * ∑' k : ℤ, W ((q / H) * (a.val / (q : ℝ) + k)) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  rw [twisted, tsum_residue q _ (summable_character W hH.ne' χ)]
  refine sum_congr rfl fun a _ => ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
    zero_add, ZMod.natCast_zmod_val]
  congr 2
  field_simp
  ring

theorem phase_residue (a : ZMod q) (j : ℤ) :
    phase (j * (a.val / (q : ℝ))) = ZMod.stdAddChar ((j : ZMod q) * a) := by
  have h := phase_std (q := q) (j * a.val)
  rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul, Int.cast_natCast,
    mul_div_assoc] at h
  exact h.symm

theorem poisson_character (W : 𝓢(ℝ, ℂ)) {H : ℝ} (hH : 0 < H)
    {χ : DC q} (hχ : χ.IsPrimitive) :
    twisted W H χ =
      ((H / q : ℝ) : ℂ) * gaussSum χ ZMod.stdAddChar * twisted (𝓕 W) (q / H) χ⁻¹ := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have h := div_pos hq hH
  let d : ℂ := ((H / q : ℝ) : ℂ)
  let f (a : ZMod q) (j : ℤ) :=
    χ a * (d * 𝓕 W (j / (q / H : ℝ)) * phase (j * (a.val / (q : ℝ))))
  have hf (a : ZMod q) (_ : a ∈ univ) : Summable (f a) := by
    apply Summable.of_norm_bounded
      (((summable_scaled (𝓕 W) h.ne').norm.mul_left ‖d‖).mul_left ‖χ a‖)
    intro j
    simp only [f, norm_mul, phase_norm, mul_one, le_refl]
  rw [twisted_split W hH, show (∑ a : ZMod q, χ a * ∑' k : ℤ,
      W (q / H * (a.val / (q : ℝ) + k))) = ∑ a, ∑' j, f a j by
    refine sum_congr rfl fun a _ => ?_
    rw [poisson W h, inv_div, ← tsum_mul_left],
    ← Summable.tsum_finsetSum hf, twisted, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [mul_assoc, ← mul_assoc (gaussSum χ _), mul_comm (gaussSum χ _) (χ⁻¹ j),
    ← gaussSum_mulShift_of_isPrimitive _ hχ j, gaussSum, sum_mul, mul_sum]
  exact sum_congr rfl fun a _ => by
    rw [AddChar.mulShift_apply]
    unfold f d
    rw [phase_residue]
    ring

theorem norm_gauss {χ : DC q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
  rw [norm_gaussSum_stdAddChar hχ, Real.sq_sqrt (by positivity)]

theorem norm_twisted_poisson (W : 𝓢(ℝ, ℂ)) {H : ℝ} (hH : 0 < H)
    {χ : DC q} (hχ : χ.IsPrimitive) :
    ‖twisted W H χ‖ ^ 2 = H ^ 2 / q * ‖twisted (𝓕 W) (q / H) χ⁻¹‖ ^ 2 := by
  rw [poisson_character W hH hχ, norm_mul, mul_pow, norm_mul, mul_pow, norm_gauss hχ,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  field_simp

omit [NeZero q] in
theorem char_conj (χ : DC q) (a : ZMod q) : conj (χ a) = χ⁻¹ a := by
  rw [← MulChar.star_eq_inv]
  rfl

omit [NeZero q] in
theorem conj_twisted (W : 𝓢(ℝ, ℂ)) (H : ℝ) (χ : DC q) :
    conj (twisted W H χ) = twisted (conjugate W) H χ⁻¹ := by
  simp only [twisted, Complex.conj_tsum, map_mul, char_conj, conjugate_apply]

end
end Smooth
end PrimeVariance
