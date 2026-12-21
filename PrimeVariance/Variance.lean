module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The unnormalised variance over reduced residue classes

We separate the real weights and the finite set of integers from the modulus.
The same identities then apply to the initial segment and to a short interval.
-/

open Finset
noncomputable section
namespace PrimeVariance
@[expose] public section

variable (q : ℕ) [NeZero q] (s : Finset ℕ) (w : ℕ → ℝ)

/-- The mass of a reduced residue class. -/
def classMass (a : (ZMod q)ˣ) : ℝ :=
  ∑ n ∈ s, if (n : ZMod q) = a.val then w n else 0

/-- Total mass on the integers prime to the modulus. -/
def unitMass : ℝ :=
  ∑ n ∈ s, if n.Coprime q then w n else 0

/-- The sum of squares around an arbitrary centre. -/
def varianceAt (c : ℝ) : ℝ := ∑ a : (ZMod q)ˣ, (classMass q s w a - c) ^ 2

/-- The centre used throughout is the empirical mean. -/
def variance : ℝ := varianceAt q s w (unitMass q s w / q.totient)

theorem totient_pos : 0 < (q.totient : ℝ) := by
  exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)

theorem sum_units_ite {R : Type*} [AddCommMonoid R] (x : ZMod q) (f : ZMod q → R) :
    (∑ a : (ZMod q)ˣ, if x = a.val then f a.val else 0) =
      if IsUnit x then f x else 0 := by
  classical
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    simp [Units.val_inj]
  · have hn (a : (ZMod q)ˣ) : x ≠ a.val := by
      rintro rfl
      exact hx a.isUnit
    simp [hn, hx]

theorem sum_classMass : (∑ a : (ZMod q)ˣ, classMass q s w a) = unitMass q s w := by
  unfold classMass unitMass
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simpa only [ZMod.isUnit_iff_coprime] using sum_units_ite q n (fun _ => w n)

theorem varianceAt_expand (c : ℝ) :
    varianceAt q s w c = (∑ a, classMass q s w a ^ 2) -
      2 * unitMass q s w * c + q.totient * c ^ 2 := by
  simp only [varianceAt, sub_sq, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← mul_sum, sum_classMass, sum_const, card_univ,
    ZMod.card_units_eq_totient, nsmul_eq_mul]

theorem variance_eq :
    variance q s w = (∑ a, classMass q s w a ^ 2) - unitMass q s w ^ 2 / q.totient := by
  have hp := (totient_pos q).ne'
  rw [variance, varianceAt_expand]
  field_simp
  ring

/-- Exact cost of displacing the centre, including the case of one unit class. -/
theorem varianceAt_eq (c : ℝ) :
    varianceAt q s w c = variance q s w +
      q.totient * (c - unitMass q s w / q.totient) ^ 2 := by
  have hp := (totient_pos q).ne'
  rw [varianceAt_expand, variance_eq]
  field_simp
  ring

theorem variance_le_varianceAt (c : ℝ) : variance q s w ≤ varianceAt q s w c := by
  rw [varianceAt_eq]
  exact le_add_of_nonneg_right (mul_nonneg (totient_pos q).le (sq_nonneg _))

/-- The initial segment in §1. -/
def initial (X : ℝ) : Finset ℕ := Icc 1 ⌊X⌋₊

/-- The interval in Theorem 1.5, open at the left endpoint. -/
def interval (X Z : ℝ) : Finset ℕ := Ioc ⌊X⌋₊ ⌊X + Z⌋₊

def psi (X : ℝ) (a : (ZMod q)ˣ) : ℝ := classMass q (initial X) ArithmeticFunction.vonMangoldt a

def psiUnits (X : ℝ) : ℝ := unitMass q (initial X) ArithmeticFunction.vonMangoldt

/-- V(X,q) in (1.1). -/
def V (X : ℝ) : ℝ := variance q (initial X) ArithmeticFunction.vonMangoldt

/-- Cost of the alternative centre in Theorem 1.1. -/
theorem shift_to_X (X : ℝ) :
    (∑ a, (psi q X a - X / q.totient) ^ 2) =
      V q X + (X - psiUnits q X) ^ 2 / q.totient := by
  have hp := (totient_pos q).ne'
  change varianceAt q (initial X) ArithmeticFunction.vonMangoldt (X / q.totient) = _
  rw [varianceAt_eq, ← V, ← psiUnits]
  field_simp

theorem V_le_shift (X : ℝ) : V q X ≤ ∑ a, (psi q X a - X / q.totient) ^ 2 :=
  variance_le_varianceAt q (initial X) ArithmeticFunction.vonMangoldt _

end
end PrimeVariance
