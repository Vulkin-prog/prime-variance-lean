module

public import Zeta23.Defs
public import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mellin transforms at zeros and translation in logarithmic coordinates -/

open Finset Filter MeasureTheory
open scoped Classical Real ComplexConjugate ArithmeticFunction Topology
noncomputable section
namespace PrimeVariance.Spectral
@[expose] public section

open Complex (I)
open Zeta23
variable {F k : ℝ → ℂ} {X C a b u δ ε : ℝ} {q n : ℕ}

/-- The factor on the critical line in logarithmic coordinates. -/
def profile (F : ℝ → ℂ) (t : ℝ) : ℂ := Real.exp (t/2) * F (Real.exp t)

/-- Translating the test by a on the real line. -/
def move (k : ℝ → ℂ) (a t : ℝ) : ℂ := k (t-a)

theorem profile_C2 (hf : ContDiff ℝ 2 F) : ContDiff ℝ 2 (profile F) := by
  unfold profile
  apply ContDiff.mul
  · exact Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => Real.exp (t/2)))
  · exact hf.comp (by fun_prop : ContDiff ℝ 2 Real.exp)

theorem profile_compact (hf : HasCompactSupport F) (hp : tsupport F ⊆ Set.Ioi 0) :
    HasCompactSupport (profile F) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (IsCompact.image_of_continuousOn (show IsCompact (tsupport F) from hf)
      (Real.continuousOn_log.mono (fun x hx => (show 0 < x from hp hx).ne'))) ?_
  intro t ht
  refine ⟨Real.exp t,subset_tsupport _ ?_,Real.log_exp _⟩
  intro h
  apply ht
  simp [profile,h]

theorem move_C2 (hk : ContDiff ℝ 2 k) (a : ℝ) : ContDiff ℝ 2 (move k a) :=
  hk.comp (contDiff_id.sub contDiff_const)

theorem move_compact (hk : HasCompactSupport k) (a : ℝ) : HasCompactSupport (move k a) :=
  hk.comp_homeomorph (Homeomorph.subRight a)

theorem paperFT_move (k : ℝ → ℂ) (a : ℝ) (z : ℂ) :
    paperFT (move k a) z = Complex.exp (I * z * a) * paperFT k z := by
  unfold paperFT
  rw [← integral_add_right_eq_self (fun t : ℝ => move k a t * Complex.exp (I*z*t)) a,
    ← integral_const_mul]
  congr 1
  ext t
  rw [move,add_sub_cancel_right,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

theorem norm_paperFT_move (k : ℝ → ℂ) (a r : ℝ) :
    ‖paperFT (move k a) r‖ = ‖paperFT k r‖ := by
  rw [paperFT_move,norm_mul,show I * (r:ℂ) * a = (↑(r*a):ℂ)*I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I,one_mul]

theorem paperFT_profile (F : ℝ → ℂ) (s : ℂ) :
    paperFT (profile F) (gammaOf s) = mellin F s := by
  rw [paperFT,mellin,← integral_comp_exp]
  congr 1
  ext t
  have he := Real.exp_pos t
  have hI : I * gammaOf s = s-1/2 := by
    rw [gammaOf,mul_div_cancel₀ _ Complex.I_ne_zero]
  rw [profile,hI,Complex.real_smul,smul_eq_mul,Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr he.ne'),← Complex.ofReal_log he.le,Real.log_exp]
  rw [Complex.ofReal_exp (t/2),Complex.ofReal_div,Complex.ofReal_ofNat]
  conv_rhs => lhs;rw [Complex.ofReal_exp]
  rw [mul_right_comm _ (F _),← Complex.exp_add,← mul_assoc,← Complex.exp_add]
  congr 2
  ring

theorem paperFT_scaled (F : ℝ → ℂ) (hx : 0 < X) (s : ℂ) :
    paperFT (move (profile F) (Real.log X)) (gammaOf s) =
      mellin F s * (X:ℂ)^(s-1/2) := by
  rw [paperFT_move,paperFT_profile,gammaOf,mul_div_cancel₀ _ Complex.I_ne_zero,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le,mul_comm (s-1/2),mul_comm]

end
end PrimeVariance.Spectral
