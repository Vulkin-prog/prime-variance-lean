module

public import PrimeVariance.Matching
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import AffineGRH.Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds on the pole-removed zeta function -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance

section
open Complex Real Filter Topology Metric New
variable {N : ℕ} [NeZero N]
/-- Adapted from the first part of New.norm_logDeriv_regularL_le in
AffineGRH.Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion. See NOTICE. -/
private lemma regularL_lower (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    (h_near : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖)
    (h_re : 1 - 1 / l ^ 25 ≤ s.re) (h_norm : ‖s‖ ≤ rexp l) :
    8 / l ^ 22 ≤ ‖regularL χ s‖ := by
  -- Compare `s` with `v = s + 2 η`, `η = l⁻²⁵`: between them `𝖿_χ` changes by at most
  -- `2 l³ · 2 η = 4 / l²²`, and `|𝖿_χ(v)| ≥ 12 / l²²`.
  have hl_pos : 0 < l := by linarith
  have exp_ge : l + 1 ≤ rexp l := add_one_le_exp l
  have inv_le : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  let η : ℝ := 1 / l ^ 25
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / l / 6 := calc
    1 / l ^ 25 ≤ 1 / l ^ 2 := by gcongr <;> linarith
    _ = 1 / l * (1 / l) := by ring
    _ ≤ 1 / l / 6 := by grw [div_eq_mul_one_div (1 / l) 6, ← inv_le]
  have bounds (z : ℂ) (hz : z ∈ closedBall s (2 * η)) :
      1 - 1 / l / 2 ≤ z.re ∧ ‖z‖ ≤ 2 * rexp l := by
    rw [mem_closedBall_iff_norm] at hz
    have h_dist : |z.re - s.re| ≤ ‖z - s‖ := by simpa using abs_re_le_norm (z - s)
    exact ⟨by linarith [(abs_le.1 h_dist).1], by linarith [norm_le_norm_sub_add z s]⟩
  have deriv_le (z : ℂ) (hz : z ∈ closedBall s (2 * η)) : ‖deriv (regularL χ) z‖ ≤ 2 * l ^ 3 :=
    norm_deriv_regularL_le χ hl hN (bounds z hz).1 (bounds z hz).2
  have hs_mem : s ∈ closedBall s (2 * η) := mem_closedBall_self (by positivity)
  let v : ℂ := s + (2 * η : ℝ)
  have dist_v : ‖v - s‖ = 2 * η := by simp [v, hη_pos.le]
  have re_v : v.re = s.re + 2 * η := by simp [v]
  have change_le : ‖regularL χ v - regularL χ s‖ ≤ 4 / l ^ 22 := calc
    _ ≤ 2 * l ^ 3 * ‖v - s‖ :=
      (convex_closedBall s (2 * η)).norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ differentiableAt_regularL χ (by linarith [(bounds z hz).1])) deriv_le hs_mem
        (mem_closedBall_iff_norm.2 dist_v.le)
    _ = 4 / l ^ 22 := by
      rw [dist_v]
      field
  have large_v : 12 / l ^ 22 ≤ ‖regularL χ v‖ :=
    div_pow_le_norm_regularL χ hl hN h_near (by linarith) (by linarith [norm_le_norm_sub_add v s])
  have large_s : 8 / l ^ 22 ≤ ‖regularL χ s‖ := calc
    _ = 12 / l ^ 22 - 4 / l ^ 22 := by ring
    _ ≤ ‖regularL χ s‖ := by linarith [norm_sub_norm_le (regularL χ v) (regularL χ s)]
  exact large_s

end

@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}

open DirichletCharacter

def regular (z : ℂ) := LFunctionTrivChar₁ 1 (1+z)

theorem regular_continuous : Continuous regular :=
  (differentiable_LFunctionTrivChar₁ 1).continuous.comp (continuous_const.add continuous_id)

@[simp] theorem regular_zero : regular 0 = 1 := by
  simp [regular,LFunctionTrivChar₁]

theorem regular_apply {z : ℂ} (hz : z ≠ 0) : regular z = z * riemannZeta (1+z) := by
  have he : 1+z ≠ 1 := by simpa
  rw [regular,LFunctionTrivChar₁,Function.update_of_ne he]
  simp [LFunctionTrivChar]

/-- A common polynomial majorant for the entire factor and its reciprocal. -/
theorem regular_poly :
    ∃ B : ℝ, 2 ≤ B ∧ ∀ z : ℂ, 0 ≤ z.re →
      regular z ≠ 0 ∧ ‖regular z‖ ≤ (B+‖z‖)^22 ∧ ‖(regular z)⁻¹‖ ≤ (B+‖z‖)^22 := by
  let χ := (1 : DirichletCharacter ℂ 1)
  have he := (tendsto_inv_atTop_zero (𝕜 := ℝ)).eventually (New.eventually_le_norm_regularL χ)
  obtain ⟨C,hC⟩ := eventually_atTop.1 he
  let B := max C (10^10)
  have hb : 10^10 ≤ B := le_max_right _ _
  refine ⟨B,by linarith,?_⟩
  intro z hz
  let l := B+‖z‖
  have hl : 10^10 ≤ l := hb.trans (le_add_of_nonneg_right (norm_nonneg _))
  have hl' : 1 ≤ l := by linarith
  have hl₀ := zero_lt_one.trans_le hl'
  have hn : ((1:ℕ):ℝ) ≤ Real.exp l := by
    rw [Nat.cast_one]; linarith [Real.add_one_le_exp l]
  have hs : 1 ≤ (1+z).re := by simp [hz]
  have hs' : ‖1+z‖ ≤ l := by
    have hu := norm_add_le (1:ℂ) z
    rw [norm_one] at hu
    unfold l
    linarith
  have hs₀ : 1 ≤ ‖1+z‖ := hs.trans (Complex.re_le_norm _)
  have hd : 8/l^22 ≤ ‖New.regularL χ (1+z)‖ :=
    regularL_lower χ hl hn (fun _ => by
      rw [one_div]
      exact hC l ((le_max_left _ _).trans (le_add_of_nonneg_right (norm_nonneg _))))
      ((sub_le_self _ (by positivity)).trans hs)
      (by linarith [Real.add_one_le_exp l])
  have hu : ‖New.regularL χ (1+z)‖ ≤ l^2 :=
    New.norm_regularL_le_sq χ hl hn ((sub_le_self _ (by positivity)).trans hs)
      (by linarith [Real.add_one_le_exp l])
  have hi : ‖regular z‖ = ‖New.regularL χ (1+z)‖ * ‖1+z‖ := by
    rw [New.regularL,norm_div,ite_eq_left (show χ = 1 from rfl),div_mul_cancel₀ _ (by linarith),
      New.entireL,ite_eq_left (show χ = 1 from rfl)]
    rfl
  have hd' : 8/l^22 ≤ ‖regular z‖ :=
    hd.trans ((le_mul_of_one_le_right (norm_nonneg _) hs₀).trans_eq hi.symm)
  have hp := lt_of_lt_of_le (by positivity : 0 < 8/l^22) hd'
  refine ⟨norm_pos_iff.mp hp,?_,?_⟩
  · rw [hi]
    exact (mul_le_mul hu hs' (norm_nonneg _) (sq_nonneg _)).trans
      ((pow_succ l 2).symm.le.trans (pow_le_pow_right₀ hl' (by decide : 3 ≤ 22)))
  · rw [norm_inv, ← one_div,div_le_iff₀ hp]
    linarith only [(div_le_iff₀ (by positivity : 0 < l^22)).mp hd']

theorem regular_ne {z : ℂ} (hz : 0 ≤ z.re) : regular z ≠ 0 :=
  (regular_poly.choose_spec.2 z hz).1


end Gaussian

end
end PrimeVariance
