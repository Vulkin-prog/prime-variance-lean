module

public import PrimeVariance.Regular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating the step of a progression from its index -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

namespace Exc

variable {W : ℝ → ℂ} {A α R H : ℝ} {i j : ℕ}

def plane (W : ℝ → ℂ) (α : ℝ) (i k : ℕ) := W (α*i*k)

theorem Regular.corner (h : Regular W A) (s y z u : ℝ) :
    ‖(W s - W (s+z)) - (W (s+y) - W (s+y+z+u))‖ ≤ A*|z| * |y| + A*|u| := by
  rw [show (W s - W (s+z)) - (W (s+y) - W (s+y+z+u)) =
    ((W (s+y+z) - W (s+y)) - (W (s+z) - W s)) + (W (s+y+z+u) - W (s+y+z)) by ring]
  apply (norm_add_le _ _).trans
  simpa only [add_sub_cancel_left] using add_le_add (h.rectangle (s+y) s z)
    (h.lipschitz (s+y+z+u) (s+y+z))

theorem Regular.column (h : Regular W A) (hH : 1 ≤ H) (hi : (i:ℝ) ≤ R)
    (hα : |α| * R * H ≤ 8) : Column H (8*A) (plane W α i) := by
  have ha := h.nn
  have hh := zero_lt_one.trans_le hH
  have hp := (Nat.cast_nonneg i).trans hi
  refine ⟨by positivity,fun j _ => (h.sup _).trans (by linarith),?_⟩
  intro j hj
  apply (h.lipschitz _ _).trans
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,← sub_sub,sub_self,zero_sub,abs_neg,
    abs_mul,Nat.abs_cast,le_div_iff₀ hh]
  calc
    _ ≤ A*(|α| * R)*H := by gcongr
    _ = (|α| * R * H)*A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hα ha

theorem Regular.column_change (h : Regular W A) (hH : 1 ≤ H) (hR : 1 ≤ R)
    (hi : (i:ℝ) ≤ R) (hα : |α| * R * H ≤ 8) :
    Column H (72*A/R) (fun k => plane W α i k - plane W α (i+1) k) := by
  have ha := h.nn
  have hh := zero_lt_one.trans_le hH
  have hr := zero_lt_one.trans_le hR
  refine ⟨by positivity,?_,?_⟩
  · intro j hj
    have hj' := (within_initial H j hj).2
    unfold plane
    apply (h.lipschitz _ _).trans
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_mul,← sub_sub,sub_self,zero_sub,
      abs_neg,abs_mul,Nat.abs_cast,le_div_iff₀ hr]
    calc
      _ ≤ A*(|α| * H)*R := by gcongr
      _ = (|α| * R * H)*A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith : |α| * R * H ≤ 72) ha
  · intro j hj
    have hj' : (j:ℝ) ≤ H := (Nat.cast_le.mpr (mem_Ico.mp hj).2.le).trans (Nat.floor_le hh.le)
    unfold plane
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,
      show α*(i+1)*j = α*i*j + α*j by ring,
      show α*i*(j+1) = α*i*j + α*i by ring,
      show α*(i+1)*(j+1) = α*i*j + α*i + α*j + α by ring]
    apply (h.corner _ _ _ _).trans
    rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast,le_div_iff₀ hh,le_div_iff₀ hr]
    calc
      _ ≤ (A*(|α| * H)*(|α| * R) + A*|α|)*H*R := by gcongr
      _ = A*((|α| * R * H)^2 + |α| * R * H) := by ring
      _ ≤ A*(8^2+8) := by gcongr
      _ = _ := by ring

/-- On the dual interval the total cost is independent of its length. -/
theorem Regular.columns (h : Regular W A) (hH : 1 ≤ H) (hR : 1 ≤ R)
    (hα : |α| * R * H ≤ 8) :
    ∃ a : ℕ → ℝ, (∀ i ∈ initial R, 0 ≤ a i) ∧ (∑ i ∈ initial R, a i) ≤ 80*A ∧
      ∀ i ∈ initial R, Column H (a i) (edge ⌊R⌋₊ (plane W α) i) := by
  have ha := h.nn
  have hr := zero_lt_one.trans_le hR
  refine ⟨fun i => if i = ⌊R⌋₊ then 8*A else 72*A/R,
    fun _ _ => by dsimp only; split <;> positivity,?_,?_⟩
  · apply (uniform_total (by positivity : 0 ≤ 72*A/R)
      (by positivity : 0 ≤ 8*A) hr.le (Nat.floor_le hr.le)).trans_eq
    rw [mul_div_cancel₀ _ hr.ne']
    ring
  · intro i hi
    have hi' := (within_initial R i hi).2
    dsimp only [edge]
    split
    · exact h.column hH hi' hα
    · exact h.column_change hH hR hi' hα


end Exc

end Mixed

end
end PrimeVariance
