module

public import PrimeVariance.Conductors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Expanding the translated test by conductor (§3) -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Translate

variable {b e u v s t : ℕ} {x w : ℤ}

def factor (t : ℕ) (w : ℤ) := (moebius t : ℂ) * ramanujan t w / t.totient

def select (e : ℕ) (w : ℤ) : ℂ :=
  if e.Coprime w.natAbs then 1 / (e.totient : ℂ) else 0

def row (v b s e : ℕ) (x w : ℤ) :=
  (moebius (v/b) : ℂ) * (b / (b.totient : ℂ)) *
    (if b.Coprime w.natAbs then ∑ a ∈ e.divisors, primSum (s*a) x w else 0)

theorem primSum_zero (h : ¬ s.Coprime w.natAbs) (a : ℕ) (x : ℤ) :
    primSum (s*a) x w = 0 := by
  refine sum_eq_zero fun χ _ => ?_
  have hχ : χ w = 0 := by
    by_contra hv
    exact h ((int_char_unit (χ := χ) hv).symm.coprime_mul_right)
  rw [hχ,_root_.map_zero,zero_mul]

theorem expand_one (hb : b ≠ 0) (he : e ≠ 0) (hc : b.Coprime e)
    (hx : (b*e).Coprime x.natAbs) (v : ℕ) (w : ℤ) :
    (if b*e ∣ (x-w).natAbs then (b : ℂ) * moebius (v/b) else 0) =
      select e w * ∑ s ∈ b.divisors, row v b s e x w := by
  have : NeZero (b*e) := ⟨mul_ne_zero hb he⟩
  have ht := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hb)
  have ht' := Nat.totient_pos.mpr (Nat.pos_of_ne_zero he)
  rw [show (if b*e ∣ (x-w).natAbs then (b : ℂ) * moebius (v/b) else 0) =
      (b : ℂ) * moebius (v/b) * (if b*e ∣ (x-w).natAbs then 1 else 0)
      by rw [mul_ite,mul_one,mul_zero], expand_congruence hx,
      sum_coprime_divisors hb he hc (fun d => primSum d x w), Nat.totient_mul hc, Nat.cast_mul]
  by_cases h : b.Coprime w.natAbs <;> by_cases h' : e.Coprime w.natAbs <;>
    simp [select,row,h,h',Nat.coprime_mul_iff_left, ← mul_sum]
  field_simp
  simp only [ite_and]

theorem rows (he : e ≠ 0) (hc : v.Coprime e)
    (hx : (v*e).Coprime x.natAbs) (w : ℤ) :
    (if e ∣ (x-w).natAbs then ramanujan v (x-w) else 0) =
      select e w * ∑ b ∈ v.divisors, ∑ s ∈ b.divisors, row v b s e x w := by
  rw [ramanujan, sum_filter, ite_sum_zero, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hd := Nat.dvd_of_mem_divisors hb
  have hc' := hc.coprime_dvd_left hd
  have hx' := hx.coprime_dvd_left (Nat.mul_dvd_mul hd (dvd_refl e))
  rw [← expand_one (Nat.pos_of_mem_divisors hb).ne' he hc' hx']
  have hi : b*e ∣ (x-w).natAbs ↔ e ∣ (x-w).natAbs ∧ b ∣ (x-w).natAbs :=
    ⟨fun h => ⟨(dvd_mul_left _ _).trans h,(dvd_mul_right _ _).trans h⟩,
      fun h => hc'.mul_dvd_of_dvd_of_dvd h.2 h.1⟩
  simp only [hi, ite_and]

theorem row_reduce (hv : Squarefree v) (hs : s ∣ v) (e : ℕ) (x w : ℤ) :
    ∑ t ∈ (v/s).divisors, row v (s*t) s e x w =
      s / (s.totient : ℂ) * factor (v/s) w * ∑ a ∈ e.divisors, primSum (s*a) x w := by
  have he : Squarefree (s*(v/s)) := by rwa [Nat.mul_div_cancel' hs]
  obtain ⟨hc,_,hz⟩ := Nat.squarefree_mul_iff.mp he
  rw [factor, ← moebius_ramanujan hz w, sum_filter, mul_sum (s := (v/s).divisors), sum_mul]
  refine sum_congr rfl fun t ht => ?_
  have hst := hc.coprime_dvd_right (Nat.dvd_of_mem_divisors ht)
  by_cases h : s.Coprime w.natAbs
  · simp only [row, ← Nat.div_div_eq_div_mul, Nat.totient_mul hst, Nat.cast_mul,
      Nat.coprime_mul_iff_left, div_eq_mul_inv, mul_inv]
    split_ifs with h₁ h₂ h₂
    · ring
    · exact (h₂ h₁.2).elim
    · exact (h₁ ⟨h,h₂⟩).elim
    · ring
  · simp only [row, primSum_zero h, sum_const_zero, mul_zero, ite_self]

/-- Character expansion with a single primitive character of conductor sa.
There is no choice of a lift in the final expression. -/
theorem expand (hv : Squarefree v) (he : e ≠ 0) (hc : v.Coprime e)
    (hx : (v*e).Coprime x.natAbs) (w : ℤ) :
    (if e ∣ (x-w).natAbs then ramanujan v (x-w) else 0) =
      select e w * ∑ s ∈ v.divisors,
        s / (s.totient : ℂ) * factor (v/s) w * ∑ a ∈ e.divisors, primSum (s*a) x w := by
  rw [rows he hc hx, sum_divisor_chain v (fun b s => row v b s e x w)]
  exact congrArg (select e w * ·)
    (sum_congr rfl fun _ hs => row_reduce hv (Nat.dvd_of_mem_divisors hs) e x w)

/-- The translated Ramanujan sum with the extra divisibility constraint on
the translate. Here u is the factor of the squarefree index shared with e. -/
theorem expand_full (hl : Squarefree (u*v)) (he : e ≠ 0) (hu : u ∣ e)
    (hc : v.Coprime e) (hx : (v*e).Coprime x.natAbs) (w : ℤ) :
    (if e ∣ (x-w).natAbs then ramanujan (u*v) (x-w) else 0) =
      u.totient * select e w * ∑ s ∈ v.divisors,
        s / (s.totient : ℂ) * factor (v/s) w * ∑ a ∈ e.divisors, primSum (s*a) x w := by
  obtain ⟨h,hsu,hsv⟩ := Nat.squarefree_mul_iff.mp hl
  rw [mul_assoc, ← expand hsv he hc hx]
  split
  next hd => rw [ramanujan_mul hsu.ne_zero hsv.ne_zero h, ramanujan_of_dvd (hu.trans hd)]
  next => rw [mul_zero]

theorem factor_norm (ht : Squarefree t) (w : ℤ) :
    ‖factor t w‖ ≤ (t.gcd w.natAbs : ℝ) / t.totient := by
  rw [factor, norm_div, norm_mul, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (norm_nonneg _)
    (norm_moebius_le t)).trans (ramanujan_norm_gcd ht w)) (by positivity)

theorem factor_norm_one (ht : Squarefree t) (w : ℤ) : ‖factor t w‖ ≤ 1 := by
  have ht₀ := Nat.pos_of_ne_zero ht.ne_zero
  have ht' := Nat.totient_pos.mpr ht₀
  rw [factor, norm_div, norm_mul, Complex.norm_natCast, div_le_one (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le t)).trans
    (ramanujan_norm_le ht₀ w)

end Translate

end
end PrimeVariance
