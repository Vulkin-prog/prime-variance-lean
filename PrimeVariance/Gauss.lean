module

public import PrimeVariance.Primitive
public import PrimeVariance.Phase
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transfer from the multiplicative to the additive large sieve -/

open Finset DirichletCharacter
open scoped Classical ComplexConjugate
noncomputable section
namespace PrimeVariance
@[expose] public section

variable {q : ℕ} [NeZero q]

theorem std_phase_mul (m : ℤ) (a : (ZMod q)ˣ) :
    ZMod.stdAddChar ((m : ZMod q) * a.val) = phase (m * (a.val.val / (q : ℝ))) := by
  have h := phase_std (q := q) (m * a.val.val)
  rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul, Int.cast_natCast,
    mul_div_assoc] at h
  exact h

theorem gauss_units (χ : DC q) (e : AddChar (ZMod q) ℂ) :
    gaussSum χ e = ∑ a : (ZMod q)ˣ, χ a.val * e a.val := by
  symm
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ (fun _ => rfl)
  intro x hx
  have hn : ¬ IsUnit x := fun ⟨u,hu⟩ => hx ⟨u,hu⟩
  rw [χ.map_nonunit hn, zero_mul]

theorem gauss_primitive (χ : DC q) (hχ : χ.IsPrimitive) (m : ℤ) :
    (∑ a : (ZMod q)ˣ, χ⁻¹ a.val * phase (m * (a.val.val / (q : ℝ)))) =
      χ m * gaussSum χ⁻¹ ZMod.stdAddChar := by
  have h := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (m : ZMod q)
  rw [inv_inv, gauss_units χ⁻¹] at h
  simp only [AddChar.mulShift_apply, std_phase_mul] at h
  exact h

def additiveSum (t : Finset ℤ) (z : ℤ → ℂ) (a : (ZMod q)ˣ) : ℂ :=
  ∑ m ∈ t, z m * phase (m * (a.val.val / (q : ℝ)))

theorem primitive_transfer (χ : DC q) (hχ : χ.IsPrimitive) (t : Finset ℤ) (z : ℤ → ℂ) :
    (q : ℝ) * ‖∑ m ∈ t, z m * χ m‖ ^ 2 =
      ‖∑ a : (ZMod q)ˣ, additiveSum t z a * χ⁻¹ a.val‖ ^ 2 := by
  have he : ∑ a : (ZMod q)ˣ, additiveSum t z a * χ⁻¹ a.val =
      (∑ m ∈ t, z m * χ m) * gaussSum χ⁻¹ ZMod.stdAddChar := by
    simp only [additiveSum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_assoc, ← gauss_primitive χ hχ m, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he, norm_mul, norm_gaussSum_stdAddChar hχ.inv, mul_pow, Real.sq_sqrt (by positivity),
    mul_comm]

/-- At one modulus the factor from enlarging the family is exactly φ(q)/q. -/
theorem multiplicative_to_additive (q : ℕ) [NeZero q] (t : Finset ℤ) (z : ℤ → ℂ) :
    ∑ χ ∈ primitive q, ‖∑ m ∈ t, z m * χ m‖ ^ 2 ≤
      ∑ a : (ZMod q)ˣ, ‖additiveSum t z a‖ ^ 2 := by
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < q from Nat.cast_pos.mpr (NeZero.pos _))).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ ψ : DC q, ‖∑ a : (ZMod q)ˣ, additiveSum t z a * ψ a.val‖ ^ 2 := by
      exact sum_le_sum_of_injOn Inv.inv inv_injective.injOn (subset_univ _)
        (fun χ hχ => (primitive_transfer χ ((mem_primitive χ).mp hχ) t z).le)
        (fun _ _ _ => sq_nonneg _)
    _ = _ := energy_units (q := q) (additiveSum t z)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le q)
      (sum_nonneg fun _ _ => sq_nonneg _)

end
end PrimeVariance
