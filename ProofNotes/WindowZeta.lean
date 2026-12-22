module

public import ProofNotes.WindowResults
public import PrimeResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Zeta alone supplies the estimate on every translated interval -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.Endpoints
@[expose] public section

open Mixed ErdosGRH

variable {f : ℝ → ℂ} {δ ρ γ β ε : ℝ}

/-- As in PrimeBridge.Zeta, now with arbitrary positive power loss
instead of the one fixed power needed in the proof of Theorem 1.5. -/
theorem square_root_mass_of_zeta (h : ZetaNonvanishingRightOfHalf) :
    squareRootMass := by
  intro δ hδ
  obtain ⟨C,hC,est⟩ := engine
  let χ : DC 1 := 1
  let η : ℝ := min (δ/4) (1/80)
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 1/2 := by exact (min_le_right _ _).trans (by norm_num)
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
    refine (remove_pole χ j).trans (le_trans ?_ (hl.trans ?_))
    · apply add_le_add_right
      simpa only [show pole χ = 1 by simp [pole,χ],ite_eq_left (show χ = 1 from rfl),
        Nat.cast_one] using ht
    · rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hx.le,← Real.rpow_add hx]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      push_cast
      linarith [show η ≤ δ/4 from min_le_left _ _]
  · have hj₀ : j = 0 := by omega
    rw [hj₀,Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1),sum_empty,norm_zero]
    positivity

theorem square_root_mass : squareRootMass :=
  square_root_mass_of_zeta (zetaNonvanishing_of_GRH New.grh)

theorem translated (hf : BoundedVariationOn f (Set.Icc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ {x Z : ℝ}, 0 ≤ x → x+Z ≤ 2*X → X^(1/2+δ) ≤ Z → estimate f x Z C ε :=
  all_windows square_root_mass hf

/-- The range of Theorem 1.5 near the upper endpoint and with the original prime-count input. -/
theorem short_top (hf : BoundedVariationOn f (Set.Icc 0 1))
    (hd : 0 < δ) (hr : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {Z : ℝ}, X^(3/5+δ) ≤ Z → Z ≤ X → top f X Z ρ ε :=
  original_top short_pnt hf hd hr he

theorem translated_top (hf : BoundedVariationOn f (Set.Icc 0 1))
    (hd : 0 < δ) (hr : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {x Z : ℝ}, 0 ≤ x → x+Z ≤ 2*X →
      X^(1/2+δ) ≤ Z → top f x Z ρ ε :=
  moving_top square_root_mass hf hd hr he

/-- Each primitive parity has the same asymptotic outside the set
estimated in local_count. Both parities use the same set. -/
theorem translated_typical (hf : BoundedVariationOn f (Set.Icc 0 1))
    (hd : 0 < δ) (hb : Real.log 2 < β) (hg : β+γ < 1) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {x Z : ℝ}, 0 ≤ x → x+Z ≤ 2*X →
      X^(1/2+δ) ≤ Z → almost f x Z γ β ε :=
  moving_typical square_root_mass hf hd hb hg he

end
end PrimeVariance.Endpoints
