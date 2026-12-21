module

public import PrimeBridge
public import PrimeVariance.PrimeCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The short-interval diagonal via the zeta function alone -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius Real
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Height
open Mixed ErdosGRH

theorem mass_of_zeta (h : ZetaNonvanishingRightOfHalf) :
    ∀ᶠ X : ℝ in atTop, PrimeMass (2*X) (X^(11/20:ℝ)) := by
  obtain ⟨C,hC,est⟩ := engine
  let χ : DC 1 := 1
  let η : ℝ := 1/80
  have he : 0 < η := by unfold η; norm_num
  have he' : η ≤ 1/2 := by unfold η; norm_num
  have hb := bridgeInput_entireL χ (fun _ hs => entireL_one_ne_zero_of_zeta h hs)
  filter_upwards [eventually_ge_atTop (16 : ℝ),bounds_range he,
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop (1+40*C/η^2))] with X hX hh hK j hj
  have hx := hh.Xpos
  by_cases hj₁ : 1 ≤ j
  · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj₁
    have ht := est hb hj' (by norm_num : (0 : ℝ) < 1) he he'
    rw [difference, Complex.ofReal_one,div_one,div_one,
      show (j : ℝ)+1+5 = j+6 by ring] at ht
    have hχ (n : ℕ) : χ n = 1 := by rw [Subsingleton.elim (n : ZMod 1) 1,map_one]
    have h₀ : ‖∑ n ∈ Icc 1 j, (↑(Λ n) - 1 : ℂ)‖ = ‖∑ n ∈ Icc 1 j, centred χ n‖ := by
      simp only [centred,hχ,mul_one,show pole χ = 1 by simp [pole,χ]]
    rw [h₀]
    have hl := contour_cost hX (le_rfl : (1:ℝ) ≤ 1)
      (one_le_pow₀ (by linarith)) hj' hj hC he he' le_rfl hh.log hK
    refine (remove_pole χ j).trans (le_trans ?_ (hl.trans_eq ?_))
    · apply add_le_add_right
      simpa only [show pole χ = 1 by simp [pole,χ],ite_eq_left (show χ = 1 from rfl),
        Nat.cast_one] using ht
    · rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx]
      congr 1
      unfold η
      norm_num
  · have hj₀ : j = 0 := by omega
    rw [hj₀,Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1),sum_empty,norm_zero]
    positivity

theorem count_of_zeta (h : ZetaNonvanishingRightOfHalf) : PrimeCountGM :=
  prime_count_of_mass (mass_of_zeta h)

theorem short_pnt_of_zeta (h : ZetaNonvanishingRightOfHalf) : ShortPNT :=
  (count_of_zeta h).short

theorem short_pnt_of_rh (h : RiemannHypothesis) : ShortPNT :=
  short_pnt_of_zeta (zetaNonvanishing_of_RH h)

end Height
end
end PrimeVariance
