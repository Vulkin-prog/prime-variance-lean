module

public import PrimeVariance.Variance
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Character expansion for the variance and a general second-moment identity -/

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace PrimeVariance
@[expose] public section

abbrev DC (q : ℕ) := DirichletCharacter ℂ q

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem char_inv (χ : DC q) (x : ZMod q) (hx : IsUnit x) :
    χ x⁻¹ = conj (χ x) := by
  have hn : ‖χ x‖ = 1 := χ.unit_norm_eq_one hx.unit
  apply mul_left_cancel₀ (show χ x ≠ 0 from norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero))
  rw [← map_mul, ZMod.mul_inv_of_unit x hx, map_one, Complex.mul_conj', hn]
  simp

/-- Kernel of a finite family of characters, without normalisation. -/
def gram (F : Finset (DC q)) (x y : ZMod q) : ℂ := ∑ χ ∈ F, conj (χ x) * χ y

theorem gram_all (x y : (ZMod q)ˣ) :
    gram univ x.val y.val = if x = y then (q.totient : ℂ) else 0 := by
  simpa only [gram, char_inv _ x.val x.isUnit, Units.val_inj] using
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ x.isUnit y.val

omit [NeZero q] in
/-- Expand the square before applying any orthogonality relation. -/
theorem gram_energy {ι : Type*} (F : Finset (DC q)) (t : Finset ι)
    (x : ι → ZMod q) (c : ι → ℂ) :
    ((∑ χ ∈ F, ‖∑ i ∈ t, c i * χ (x i)‖ ^ 2 : ℝ) : ℂ) =
    ∑ i ∈ t, ∑ j ∈ t, conj (c i) * c j * gram F (x i) (x j) := by
  push_cast only [Complex.ofReal_sum]
  have hs (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  simp only [hs, map_sum, map_mul, sum_mul]
  simp only [gram, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun χ _ => by ring

/-- Parseval on the group of units. -/
theorem energy_units (g : (ZMod q)ˣ → ℂ) :
    (∑ χ : DC q, ‖∑ a, g a * χ a.val‖ ^ 2) =
      q.totient * ∑ a, ‖g a‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [gram_energy univ univ (fun a : (ZMod q)ˣ => a.val) g]
  simp only [gram_all, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_comm (conj _), Complex.mul_conj', Complex.ofReal_pow, mul_comm]

/-- Character sum for an arbitrary real weight. -/
def twist (s : Finset ℕ) (w : ℕ → ℝ) (χ : DC q) : ℂ := ∑ n ∈ s, (w n : ℂ) * χ n

theorem twist_eq (s : Finset ℕ) (w : ℕ → ℝ) (χ : DC q) :
    twist s w χ = ∑ a : (ZMod q)ˣ, (classMass q s w a : ℂ) * χ a.val := by
  simp only [classMass, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero,
    sum_mul, ite_mul, zero_mul, twist]
  rw [sum_comm (s := (univ : Finset (ZMod q)ˣ))]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_units_ite q n (fun x => (w n : ℂ) * χ x)]
  split_ifs with h
  · rfl
  · rw [χ.map_nonunit h, mul_zero]

theorem twist_one (s : Finset ℕ) (w : ℕ → ℝ) :
    twist s w (1 : DC q) = (unitMass q s w : ℂ) := by
  rw [twist_eq, ← sum_classMass, Complex.ofReal_sum]
  exact sum_congr rfl fun a _ => by rw [MulChar.one_apply a.isUnit, mul_one]

/-- The nonprincipal characters account for exactly the empirical variance. -/
theorem parseval (q : ℕ) [NeZero q] (s : Finset ℕ) (w : ℕ → ℝ) :
    variance q s w = (∑ χ ∈ (univ : Finset (DC q)).erase 1, ‖twist s w χ‖ ^ 2) /
      q.totient := by
  have h := energy_units (q := q) (fun a => (classMass q s w a : ℂ))
  simp only [← twist_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [← add_sum_erase _ _ (mem_univ (1 : DC q)), twist_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [variance_eq, eq_div_iff (totient_pos q).ne']
  have hp := (totient_pos q).ne'
  rw [sub_mul, div_mul_cancel₀ _ hp, mul_comm, ← h]
  ring

def A (X : ℝ) (χ : DC q) : ℂ := twist (initial X) ArithmeticFunction.vonMangoldt χ

/-- The sharp-cutoff formula (1.4). -/
theorem V_eq (q : ℕ) [NeZero q] (X : ℝ) :
    V q X = (∑ χ ∈ (univ : Finset (DC q)).erase 1, ‖A X χ‖ ^ 2) / q.totient :=
  parseval q _ _

end
end PrimeVariance
