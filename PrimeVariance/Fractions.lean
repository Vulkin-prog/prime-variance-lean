module

public import PrimeVariance.Character
public import PrimeVariance.Spacing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Congruent rational points in a rectangle

Pairwise distinct values are sufficient. We never need a coprimality
assumption between the numerator and denominator of the same fraction.
-/

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace PrimeVariance
@[expose] public section

/-- A list of distinct positive fractions whose two entries are units modulo q. -/
structure FractionBox (ι : Type*) (q : ℕ) (U J : ℝ) where
  num : ι → ℕ
  den : ι → ℕ
  num_pos : ∀ i, 0 < num i
  den_pos : ∀ i, 0 < den i
  num_le : ∀ i, (num i : ℝ) ≤ U
  den_le : ∀ i, (den i : ℝ) ≤ J
  num_unit : ∀ i, (num i).Coprime q
  den_unit : ∀ i, (den i).Coprime q
  distinct : ∀ i j, i ≠ j → num i * den j ≠ den i * num j

namespace FractionBox
variable {ι : Type*} {q r : ℕ} {U J : ℝ} (B : FractionBox ι q U J)

include B in
theorem U_pos (i : ι) : 0 < U := lt_of_lt_of_le (by exact_mod_cast B.num_pos i) (B.num_le i)
include B in
theorem J_pos (i : ι) : 0 < J := lt_of_lt_of_le (by exact_mod_cast B.den_pos i) (B.den_le i)

def point (i : ι) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime (B.num i) (B.num_unit i) * (ZMod.unitOfCoprime (B.den i) (B.den_unit i))⁻¹

theorem point_mul (i : ι) : (B.point i).val * B.den i = (B.num i : ZMod q) := by
  rw [point, Units.val_mul, ← ZMod.coe_unitOfCoprime (B.den i) (B.den_unit i),
    mul_assoc, Units.inv_mul, mul_one, ZMod.coe_unitOfCoprime]

theorem eval_point (i : ι) (χ : DC q) :
    χ (B.point i).val = χ (B.num i) * conj (χ (B.den i)) := by
  rw [point, Units.val_mul, map_mul, ← ZMod.inv_coe_unit, char_inv _ _ (Units.isUnit _),
    ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]

/-- Reduction to any divisor of q. -/
def red (r : ℕ) (i : ι) : ZMod r := ZMod.cast (B.point i).val

theorem red_mul (hr : r ∣ q) (i : ι) :
    B.red r i * B.den i = (B.num i : ZMod r) := by
  simpa only [map_mul, map_natCast, ZMod.castHom_apply, ZMod.cast_natCast hr, red] using
    congrArg (ZMod.castHom hr (ZMod r)) (B.point_mul i)

def signed (t : ι × Bool) : ℤ := if t.2 then (B.num t.1 : ℤ) else -(B.num t.1 : ℤ)

def image (r : ℕ) (t : ι × Bool) : ZMod r := if t.2 then B.red r t.1 else -B.red r t.1

theorem signed_cast (hr : r ∣ q) (t : ι × Bool) :
    (B.signed t : ZMod r) = B.image r t * B.den t.1 := by
  rcases t with ⟨i, _ | _⟩ <;> simp [signed, image, neg_mul, B.red_mul hr]

def det (x y : ι × Bool) : ℤ :=
  B.signed x * B.den y.1 - B.den x.1 * B.signed y

theorem det_ne {x y : ι × Bool} (hne : x ≠ y) : B.det x y ≠ 0 := by
  rcases x with ⟨i, b⟩
  rcases y with ⟨j, c⟩
  have hp : (0 : ℤ) < B.num i * (B.den j : ℤ) :=
    by exact_mod_cast Nat.mul_pos (B.num_pos i) (B.den_pos j)
  have ht : (0 : ℤ) < B.den i * (B.num j : ℤ) :=
    by exact_mod_cast Nat.mul_pos (B.den_pos i) (B.num_pos j)
  by_cases hij : i = j
  · subst j
    cases b <;> cases c <;> simp [det, signed] at hne ⊢ <;> linarith
  have hdiff : (B.num i : ℤ) * B.den j ≠ (B.den i : ℤ) * B.num j := by
    exact_mod_cast B.distinct i j hij
  cases b <;> cases c <;> simp only [det, signed, Bool.false_eq_true, ite_false, ite_true] <;>
    intro he <;> apply hdiff <;> linarith

theorem dvd_det (hr : r ∣ q) {x y : ι × Bool} (h : B.image r x = B.image r y) :
    (r : ℤ) ∣ B.det x y := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, det, Int.cast_sub, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, Int.cast_natCast, B.signed_cast hr, B.signed_cast hr, h]
  ring

variable [Fintype ι]

/-- The two signs are counted with multiplicity even modulo 1 and 2. -/
def fiber (r : ℕ) (z : ZMod r) := univ.filter (fun t => z = B.image r t)

/-- A log-free bound for the joint signed fibre, including its first point. -/
theorem fiber_bound (hr : r ∣ q) (hr0 : 0 < r) (z : ZMod r) (hU : 0 < U) (hJ : 0 < J) :
    ((B.fiber r z).card : ℝ) ≤ 1 + 4 * (U * J / r) := by
  apply Spacing.rectangle (B.fiber r z) (fun t => (B.signed t : ℝ))
    (fun t => (B.den t.1 : ℝ)) hU hJ (by exact_mod_cast hr0)
  · intro t _
    rcases t with ⟨i, _ | _⟩ <;> simpa [signed] using B.num_le i
  · exact fun t _ => ⟨by exact_mod_cast B.den_pos t.1, B.den_le t.1⟩
  · intro x hx y hy hne
    have hc := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    have hv : (r : ℤ) ≤ |B.det x y| :=
      Int.le_of_dvd (abs_pos.mpr (B.det_ne hne)) ((dvd_abs _ _).mpr (B.dvd_det hr hc))
    have ht : (r : ℝ) ≤ |(B.det x y : ℝ)| := by exact_mod_cast hv
    simpa only [det, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using ht

/-- Number of the two sign choices that give equality modulo r. -/
def hits (r : ℕ) (i j : ι) : ℝ :=
  (if B.red r i = B.red r j then 1 else 0) +
  (if B.red r i = -B.red r j then 1 else 0)

theorem sum_hits (r : ℕ) (i : ι) :
    ∑ j : ι, B.hits r i j = ((B.fiber r (B.red r i)).card : ℝ) := by
  rw [fiber, card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  simp only [hits, Fintype.sum_bool, image, Bool.false_eq_true, ite_false, ite_true,
    apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]

theorem offdiag_hits (hr : r ∣ q) (hr0 : 0 < r) (i : ι) :
    ∑ j ∈ univ.erase i, B.hits r i j ≤ 4 * (U * J / r) := by
  rw [sum_erase_eq_sub (mem_univ i), B.sum_hits]
  have hi : 1 ≤ B.hits r i i := by
    simp only [hits, ↓reduceIte]
    split <;> norm_num
  linarith [B.fiber_bound hr hr0 (B.red r i) (B.U_pos i) (B.J_pos i)]

end FractionBox
end
end PrimeVariance
