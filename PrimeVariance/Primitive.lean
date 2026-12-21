module

public import PrimeVariance.Character
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Ring

/-! # Conductor inversion and projection to one parity (§3) -/

open Finset DirichletCharacter
open scoped Classical ComplexConjugate
noncomputable section
namespace PrimeVariance
@[expose] public section

/-- Two allowed parities. -/
inductive Sign
  | even
  | odd
  deriving DecidableEq, Fintype

def Sign.val : Sign → ℂ
  | .even => 1
  | .odd => -1

@[simp] theorem Sign.norm (σ : Sign) : ‖σ.val‖ = 1 := by cases σ <;> simp [val]

def primitive (q : ℕ) : Finset (DC q) := univ.filter IsPrimitive

def family (q : ℕ) (σ : Sign) : Finset (DC q) :=
  (primitive q).filter (fun χ => χ (-1) = σ.val)

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
@[simp] theorem mem_primitive (χ : DC q) : χ ∈ primitive q ↔ χ.conductor = q := by
  simp [primitive, isPrimitive_def]

omit [NeZero q] in
@[simp] theorem mem_family (χ : DC q) (σ : Sign) :
    χ ∈ family q σ ↔ χ.conductor = q ∧ χ (-1) = σ.val := by
  simp [family]

/-- A form of Möbius inversion that acts on a single conductor. -/
theorem moebius_select (c : ℕ) :
    (∑ r ∈ q.divisors, (ArithmeticFunction.moebius (q / r) : ℂ) *
      (if c ∣ r then 1 else 0)) = if c = q then 1 else 0 := by
  rw [← Nat.sum_divisorsAntidiagonal' (fun d r =>
    (ArithmeticFunction.moebius d : ℂ) * (if c ∣ r then 1 else 0))]
  refine (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun n => if c = n then (1 : ℂ) else 0)
    (g := fun n => if c ∣ n then (1 : ℂ) else 0)).mp ?_ q (NeZero.pos _)
  intro n hn
  simp only [sum_ite_eq, Nat.mem_divisors, and_iff_left hn.ne']

/-- The characters with conductor dividing r are exactly the lifts from r. -/
theorem sum_lifts {r : ℕ} (hr : r ∣ q) (g : DC q → ℂ) :
    (∑ χ : DC q, (if χ.conductor ∣ r then (1 : ℂ) else 0) * g χ) =
    ∑ ψ : DC r, g (changeLevel hr ψ) := by
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  symm
  refine sum_bij (fun ψ _ => changeLevel hr ψ) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ψ _
    exact mem_filter.mpr ⟨mem_univ _, (mem_conductorSet_iff_conductor_dvd _ hr).mp
      (changeLevel_factorsThrough ψ hr)⟩
  · intro ψ _ ψ' _ h
    exact changeLevel_injective hr h
  · intro χ hχ
    have h : χ.FactorsThrough r :=
      (mem_conductorSet_iff_conductor_dvd χ hr).mpr (mem_filter.mp hχ).2
    exact ⟨h.χ₀, mem_univ _, h.eq_changeLevel.symm⟩

/-- Primitive orthogonality before the parity projection. -/
theorem gram_primitive (x y : (ZMod q)ˣ) :
    gram (primitive q) x.val y.val =
    ∑ r ∈ q.divisors, (ArithmeticFunction.moebius (q / r) : ℂ) *
      (if (ZMod.cast x.val : ZMod r) = ZMod.cast y.val then (r.totient : ℂ) else 0) := by
  let g (χ : DC q) := conj (χ x.val) * χ y.val
  calc
    _ = ∑ χ : DC q, (if χ.conductor = q then (1 : ℂ) else 0) * g χ := by
      simp only [gram, primitive, isPrimitive_def, sum_filter, ite_mul, one_mul, zero_mul, g]
    _ = ∑ r ∈ q.divisors, (ArithmeticFunction.moebius (q / r) : ℂ) *
          ∑ χ : DC q, (if χ.conductor ∣ r then (1 : ℂ) else 0) * g χ := by
      simp only [← moebius_select, sum_mul, mul_assoc]
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      refine sum_congr rfl fun r hr => ?_
      have hd := Nat.dvd_of_mem_divisors hr
      have : NeZero r := ⟨(Nat.pos_of_mem_divisors hr).ne'⟩
      rw [sum_lifts hd g]
      congr 1
      simpa only [g, gram, changeLevel_eq_cast_of_dvd, ← Units.val_inj, ZMod.unitsMap_val]
        using gram_all (ZMod.unitsMap hd x) (ZMod.unitsMap hd y)

omit [NeZero q] in
theorem parity_weight (χ : DC q) (σ : Sign) :
    (if χ (-1) = σ.val then (1 : ℂ) else 0) = (1 + σ.val * χ (-1)) / 2 := by
  rcases χ.even_or_odd with h | h
  · change χ (-1) = 1 at h
    cases σ <;> norm_num [Sign.val, h]
  · change χ (-1) = -1 at h
    cases σ <;> norm_num [Sign.val, h]

omit [NeZero q] in
theorem gram_family_eq (σ : Sign) (x y : ZMod q) :
    gram (family q σ) x y =
      (gram (primitive q) x y + σ.val * gram (primitive q) x (-y)) / 2 := by
  simp only [gram, family, sum_filter, mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun χ _ => ?_
  rw [← one_mul (conj (χ x) * χ y), ← zero_mul (conj (χ x) * χ y), ← ite_mul,
    parity_weight, ← neg_one_mul y, map_mul]
  ring

/-- Equation (3.1), written as a sum over r dividing q. -/
theorem gram_family (σ : Sign) (x y : (ZMod q)ˣ) :
    gram (family q σ) x.val y.val =
    (∑ r ∈ q.divisors, (ArithmeticFunction.moebius (q / r) : ℂ) *
      ((if (ZMod.cast x.val : ZMod r) = ZMod.cast y.val then (r.totient : ℂ) else 0) +
      σ.val * (if (ZMod.cast x.val : ZMod r) = -(ZMod.cast y.val : ZMod r)
               then (r.totient : ℂ) else 0))) / 2 := by
  rw [gram_family_eq, ← Units.val_neg, gram_primitive, gram_primitive, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun r hr => ?_
  have hd := Nat.dvd_of_mem_divisors hr
  rw [Units.val_neg, ← ZMod.castHom_apply (h := hd) (-y.val), map_neg, ZMod.castHom_apply]
  ring

end
end PrimeVariance
