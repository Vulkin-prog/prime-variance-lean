module

public import PrimeVariance.DivisorSums
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing once over the exact conductor -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

open DirichletCharacter

variable {q d : ℕ} [NeZero q]

theorem sum_conductor {R : Type*} [AddCommMonoid R] (hd : d ∣ q) (f : DC q → R) :
    ∑ χ : DC q with χ.conductor = d, f χ =
      ∑ ψ ∈ primitive d, f (changeLevel hd ψ) := by
  symm
  refine sum_bij (fun ψ _ => changeLevel hd ψ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ψ hψ
    exact mem_filter.mpr ⟨mem_univ _, (ψ.conductor_changeLevel hd).trans
      ((mem_primitive _).mp hψ)⟩
  · intro ψ _ ψ' _ he
    exact changeLevel_injective hd he
  · intro χ hχ
    obtain ⟨_,hχ⟩ := mem_filter.mp hχ
    subst d
    exact ⟨χ.primitiveCharacter,(mem_primitive _).mpr χ.primitiveCharacter_isPrimitive,
      χ.changeLevel_primitiveCharacter⟩

theorem sum_conductors {R : Type*} [AddCommMonoid R] (f : DC q → R)
    (g : ∀ d : ℕ, DC d → R)
    (h : ∀ d (hd : d ∣ q) (ψ : DC d), ψ ∈ primitive d → f (changeLevel hd ψ) = g d ψ) :
    ∑ χ : DC q, f χ = ∑ d ∈ q.divisors, ∑ ψ ∈ primitive d, g d ψ := by
  have hm (χ : DC q) (_ : χ ∈ univ) : χ.conductor ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne _⟩
  rw [← sum_fiberwise_of_maps_to hm f]
  refine sum_congr rfl fun d hd => ?_
  have hd' := Nat.dvd_of_mem_divisors hd
  rw [sum_conductor hd']
  exact sum_congr rfl (h d hd')

omit [NeZero q] in
theorem coprime_int {w : ℤ} (h : q.Coprime w.natAbs) : IsCoprime w (q : ℤ) := by
  simpa only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] using h.symm

omit [NeZero q] in
theorem unit_int {w : ℤ} (h : q.Coprime w.natAbs) : IsUnit (w : ZMod q) := by
  by_contra hn
  exact ((1 : DC q).apply_ne_zero_iff w).mpr (coprime_int h) ((1 : DC q).map_nonunit hn)

omit [NeZero q] in
theorem sub_dvd_iff {x w : ℤ} : q ∣ (x-w).natAbs ↔ (x : ZMod q) = w := by
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]

/-- The order of the arguments is chosen for the kernel χ(x) times conjugate χ(w). -/
def primSum (q : ℕ) (x w : ℤ) : ℂ := gram (primitive q) w x

theorem sum_primSum {x w : ℤ} (hx : q.Coprime x.natAbs) (hw : q.Coprime w.natAbs) :
    ∑ d ∈ q.divisors, primSum d x w =
      if q ∣ (x-w).natAbs then (q.totient : ℂ) else 0 := by
  have he : gram univ (w : ZMod q) x = ∑ d ∈ q.divisors, primSum d x w := by
    refine sum_conductors (q := q) (fun (χ : DC q) => conj (χ w) * χ x) (fun d (χ : DC d) => conj (χ w) * χ x) ?_
    intro d hd ψ _
    rw [changeLevel_eq_cast_of_dvd' _ hd (coprime_int hw),
      changeLevel_eq_cast_of_dvd' _ hd (coprime_int hx)]
  rw [← he]
  simpa only [Units.ext_iff, IsUnit.unit_spec, sub_dvd_iff, eq_comm] using
    gram_all (unit_int hw).unit (unit_int hx).unit

/-- The factor on the right vanishes on nonunits, including when a lower
conductor alone would fail to detect them. -/
theorem expand_congruence {x : ℤ} (hx : q.Coprime x.natAbs) (w : ℤ) :
    (if q ∣ (x-w).natAbs then (1 : ℂ) else 0) =
      (if q.Coprime w.natAbs then 1 / (q.totient : ℂ) else 0) *
        ∑ d ∈ q.divisors, primSum d x w := by
  by_cases hw : q.Coprime w.natAbs
  · have ht := Nat.totient_pos.mpr (NeZero.pos q)
    rw [sum_primSum hx hw, ite_eq_left hw]
    split <;> simp [ht.ne']
  have hn : ¬ q ∣ (x-w).natAbs := by
    intro he
    have hu : (1 : DC q) w ≠ 0 := by
      rw [← sub_dvd_iff.mp he, MulChar.one_apply (unit_int hx)]
      exact one_ne_zero
    exact hw (by simpa only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast,
      Nat.coprime_comm] using ((1 : DC q).apply_ne_zero_iff w).mp hu)
  simp [hw,hn]

end
end PrimeVariance
