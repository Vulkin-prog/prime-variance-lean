module

public import PrimeVariance.PrimeInput
public import ErdosGRH.Bridge.Engine
public import ErdosGRH.Bridge.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform sharp prime estimates via the integrated explicit formula -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open ErdosGRH

/-- Unit forward difference, adapted from Chowla.PrimeTwist.Regular.
The upstream revision and license are recorded in NOTICE. -/
theorem difference (a : ℕ → ℂ) (j : ℕ) :
    psi1 a (j + 1) - psi1 a j = ∑ n ∈ Icc 1 j, a n := by
  unfold psi1
  rw [← Nat.cast_succ, Nat.floor_natCast, Nat.floor_natCast, sum_Icc_succ_top (by omega)]
  simp only [Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one, Nat.cast_succ,
    sub_self, mul_zero, add_zero]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem pole_bound {m : ℕ} (χ : DC m) : ‖pole χ * ((1:ℂ)/2)‖ ≤ 1 := by
  unfold pole
  split <;> norm_num

theorem remove_pole {m : ℕ} (χ : DC m) (j : ℕ) :
    ‖∑ n ∈ Icc 1 j, centred χ n‖ ≤
      1 + ‖(∑ n ∈ Icc 1 j, χ n * (Λ n : ℂ)) -
        pole χ * ((j - 1 + 1/2 : ℝ) : ℂ)‖ := by
  have he : ∑ n ∈ Icc 1 j, centred χ n =
      ((∑ n ∈ Icc 1 j, χ n * (Λ n : ℂ)) - pole χ * ((j - 1 + 1/2 : ℝ) : ℂ)) -
        pole χ * (1/2) := by
    simp only [centred,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,
      Nat.add_sub_cancel,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_natCast,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    simp_rw [mul_comm (χ _) (↑(Λ _) : ℂ)]
    ring
  rw [he,add_comm (1 : ℝ)]
  exact (norm_sub_le _ _).trans (add_le_add_right (pole_bound χ) _)

theorem contour_of_nonvanishing (h : DirichletLNonvanishingRightOfHalf) :
    ContourTwists := by
  obtain ⟨C,hC,est⟩ := engine
  refine ⟨C,hC,?_⟩
  intro m hm χ j hj η hη hη'
  have hb := bridgeInput_entireL χ (fun _ hs => entireL_ne_zero_of_GRH h χ hs)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have ht := est hb hj' (by norm_num : (0 : ℝ) < 1) hη hη'
  rw [difference, Complex.ofReal_one,div_one,div_one,
    show (j : ℝ)+1+5 = j+6 by ring] at ht
  apply (remove_pole χ j).trans
  apply add_le_add_right
  by_cases he : χ = 1 <;> simpa [pole,he] using ht

theorem uniform_of_nonvanishing (h : DirichletLNonvanishingRightOfHalf) :
    UniformTwists :=
  (contour_of_nonvanishing h).uniform

end Mixed

end
end PrimeVariance
