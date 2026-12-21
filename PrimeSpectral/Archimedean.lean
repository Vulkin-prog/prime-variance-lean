module

public import PrimeSpectral.Prime
public import Zeta23.ThmE.EFLitChi
public import Zeta23.ThmE.Statement
import Zeta23.ThmE.GammaFactsChiProof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The conductor term vanishes after translating the test away from zero -/

open Finset Filter MeasureTheory
open scoped Classical Real ComplexConjugate ArithmeticFunction Topology
noncomputable section
namespace PrimeVariance.Spectral
@[expose] public section

open Complex (I)
open Zeta23
variable {F k : ℝ → ℂ} {X C a b u δ ε : ℝ} {q n : ℕ}

open ThmE

variable {κ : ℕ}

theorem integral_paperFT_zero (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k) (hz : k 0 = 0) :
    (∫ r : ℝ, paperFT k r) = 0 := by
  have hh := EF.paper_inversion hk.continuous (hk.continuous.integrable_of_hasCompactSupport hc)
    (EF.integrable_fourier_of_contDiff_two hk hc) 0
  rw [hz] at hh
  have ht : (1/(2*(π:ℂ))) * (∫ r : ℝ, paperFT k r) = 0 := by simpa using hh.symm
  have hpi : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact (mul_eq_zero.mp ht).resolve_left (one_div_ne_zero (mul_ne_zero (by norm_num) hpi))

/-- The factor containing log q has integral zero even when q varies with X. -/
theorem remove_conductor (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k)
    (hz : k 0 = 0) (hκ : κ ≤ 1) (q : ℕ) :
    (∫ r : ℝ, paperFT k r * (muq κ q r : ℂ)) =
      ∫ r : ℝ, paperFT k r * (muq κ 1 r : ℂ) := by
  let c : ℂ := ↑((1 / (2 * π)) * (Real.log (q / π) - Real.log (1 / π)))
  have hp (r : ℝ) : paperFT k r * (muq κ q r : ℂ) =
      paperFT k r * (muq κ 1 r : ℂ) + c * paperFT k r := by
    unfold muq c
    push_cast
    ring
  have hi := integrable_paperFT_mul_muq hk hc
    (GammaChi.gammaFactsChi hκ (le_refl 1)) (le_refl 1)
  have hj := (EF.integrable_paperFT_ofReal (EF.integrable_fourier_of_contDiff_two hk hc)).const_mul c
  simp_rw [hp]
  rw [integral_add hi hj,integral_const_mul,integral_paperFT_zero hk hc hz,mul_zero,add_zero]

/-- A fixed constant for each parity. Translation of k only changes the phase. -/
def archCost (κ : ℕ) (k : ℝ → ℂ) : ℝ :=
  ∫ r : ℝ, ‖paperFT k r * (muq κ 1 r : ℂ)‖

def cost (F : ℝ → ℂ) := max (archCost 0 (profile F)) (archCost 1 (profile F))

theorem arch_le (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k)
    (hz : move k a 0 = 0) (hκ : κ ≤ 1) (q : ℕ) :
    ‖∫ r : ℝ, paperFT (move k a) r * (muq κ q r : ℂ)‖ ≤ archCost κ k := by
  rw [remove_conductor (move_C2 hk a) (move_compact hc a) hz hκ]
  apply (norm_integral_le_integral_norm _).trans
  simp only [archCost,norm_mul,norm_paperFT_move,le_refl]

theorem arch_le_cost (hb : Bounds F a C) (hf : ContDiff ℝ 2 F)
    (hc : HasCompactSupport F) (hp : tsupport F ⊆ Set.Ioi 0)
    (hx : 0 < X) (hax : 1 < a*X) (χ : DC q) [NeZero q] :
    ‖∫ r : ℝ, paperFT (move (profile F) (Real.log X)) r *
      (muq (parity χ) q r : ℂ)‖ ≤ cost F := by
  have hκ : parity χ ≤ 1 := by unfold parity; split <;> norm_num
  apply (arch_le (profile_C2 hf) (profile_compact hc hp) (hb.move_nonpos hx hax le_rfl) hκ q).trans
  unfold cost parity
  split
  · exact le_max_left _ _
  · exact le_max_right _ _

end
end PrimeVariance.Spectral
