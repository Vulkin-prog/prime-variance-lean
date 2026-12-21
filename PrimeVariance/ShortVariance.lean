module

public import PrimeVariance.ShortCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Complex residue class variance for interval sums -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

variable {q : ℕ} [NeZero q]

theorem nonprincipal_units {χ : DC q} (hχ : χ ≠ 1) :
    ∑ a : (ZMod q)ˣ, χ a.val = 0 := by
  obtain ⟨b,hb⟩ := MulChar.ne_one_iff.mp hχ
  refine eq_zero_of_mul_eq_self_left hb ?_
  simpa only [mul_sum, ← map_mul, Equiv.coe_mulLeft, Units.val_mul] using
    (Equiv.mulLeft b).bijective.sum_comp (fun a : (ZMod q)ˣ => χ a.val)

def cMean (g : (ZMod q)ˣ → ℂ) : ℂ := (∑ a, g a) / q.totient

theorem complex_parseval (g : (ZMod q)ˣ → ℂ) :
    ∑ a, ‖g a - cMean g‖^2 = liftedMass q (fun χ => ∑ a, g a * χ a.val) := by
  have he := energy_units (fun a => g a - cMean g)
  have ht := Nat.totient_pos.mpr (NeZero.pos q)
  have hm : (∑ a : (ZMod q)ˣ, (g a - cMean g) * (1 : DC q) a.val) = 0 := by
    simp only [MulChar.one_apply (Units.isUnit _),mul_one,sum_sub_distrib,sum_const,
      card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,cMean]
    rw [mul_div_cancel₀ _ (by positivity),sub_self]
  rw [← add_sum_erase _ _ (mem_univ (1 : DC q)),hm,norm_zero,zero_pow (by decide : 2 ≠ 0),
    zero_add] at he
  rw [liftedMass,eq_div_iff (totient_pos _).ne',mul_comm,← he]
  refine sum_congr rfl fun χ hc => ?_
  simp only [sub_mul,sum_sub_distrib,← mul_sum,
    nonprincipal_units (mem_erase.mp hc).1,mul_zero,sub_zero]

/-- D_a with complex weights on the left-open, right-closed interval. -/
def Dclass (q : ℕ) (f : ℝ → ℂ) (x Z : ℝ) (a : (ZMod q)ˣ) : ℂ :=
  ∑ n ∈ interval x Z, if (n : ZMod q) = a.val then mangoldtWeight (sample f x Z) n else 0

def Dvariance (q : ℕ) [NeZero q] (f : ℝ → ℂ) (x Z : ℝ) : ℝ :=
  ∑ a : (ZMod q)ˣ, ‖Dclass q f x Z a - cMean (Dclass q f x Z)‖^2

theorem D_eq (f : ℝ → ℂ) (x Z : ℝ) (χ : DC q) :
    D f x Z χ = ∑ a, Dclass q f x Z a * χ a.val := by
  simp only [Dclass,sum_mul,ite_mul,zero_mul,D]
  rw [sum_comm (s := (univ : Finset (ZMod q)ˣ))]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_units_ite q n (fun u => mangoldtWeight (sample f x Z) n * χ u)]
  split_ifs with h
  · rfl
  · rw [χ.map_nonunit h,mul_zero]

theorem Dvariance_eq (q : ℕ) [NeZero q] (f : ℝ → ℂ) (x Z : ℝ) :
    Dvariance q f x Z = liftedMass q (D f x Z) := by
  rw [Dvariance,complex_parseval]
  exact congrArg (liftedMass q) (funext fun χ => (D_eq _ _ _ χ).symm)

omit [NeZero q] in
theorem primeSum_one (f : ℝ → ℂ) (x Z : ℝ) (χ : DC q) :
    primeSum f x Z 1 χ = D f x Z χ := by rw [primeSum,one_mul]; rfl


end Mixed

end
end PrimeVariance
