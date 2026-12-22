module

public import ProofNotes.SharpEdges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integral estimates for the cutoff and its two derivatives -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.DensityProof
@[expose] public section

open MeasureTheory Mixed
variable {X Y Z K T A B D M R L a b t x y u v τ β η δ ε θ ν : ℝ}
variable {s : ℂ} {g : ℝ → ℝ} {f : ℝ → ℂ}
variable {i j k l m n q : ℕ}

theorem sharp_l1 (hx : 1 ≤ X) (hj : 1 ≤ j) (hu : (j:ℝ) ≤ 2*X) :
    (∫ t, ‖sharpCut X j t‖) ≤ Real.log (4*X) := by
  let s := Set.Icc (0:ℝ) (Real.log (4*X))
  have hl := Real.log_nonneg (by linarith : 1 ≤ 4*X)
  have he (t : ℝ) (ht : t ∉ s) : ‖sharpCut X j t‖ = 0 := by
    exact norm_eq_zero.mpr (by_contra fun h => ht (sharp_support hx hj hu h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero he]
  have hi := ((sharp_smooth X j).continuous.integrable_of_hasCompactSupport
    (μ := volume) (sharp_compact hx hj hu)).norm
  refine (integral_mono hi.integrableOn
    (integrableOn_const (μ := volume) (s := s) (C := (1:ℝ)) (by simp [s]))
    fun t => (Real.norm_eq_abs _).le.trans (sharp_bound X j t)).trans_eq ?_
  simp [s,Real.volume_real_Icc,hl]

theorem minus_l1 {h : ℝ → ℝ} (hg : Integrable g) (hh : Integrable h) :
    (∫ t, ‖(g-h) t‖) ≤ (∫ t, ‖g t‖) + (∫ t, ‖h t‖) := by
  rw [← integral_add hg.norm hh.norm]
  exact integral_mono (hg.sub hh).norm (hg.norm.add hh.norm) fun t => norm_sub_le _ _

theorem sharp_diff₁ (X : ℝ) (j : ℕ) :
    deriv (sharpCut X j) = deriv (edgeUp X (edgeAt 1)) - deriv (edgeUp X (edgeAt j)) := by
  exact funext fun t => deriv_sub ((edge_smooth X _).differentiable (by norm_num) t)
    ((edge_smooth X _).differentiable (by norm_num) t)

theorem sharp_diff₂ (X : ℝ) (j : ℕ) :
    deriv (deriv (sharpCut X j)) =
      deriv (deriv (edgeUp X (edgeAt 1))) - deriv (deriv (edgeUp X (edgeAt j))) := by
  rw [sharp_diff₁]
  exact funext fun t => deriv_sub ((smooth_once (edge_smooth X _)).differentiable one_ne_zero t)
    ((smooth_once (edge_smooth X _)).differentiable one_ne_zero t)

theorem sharp_d1_l1 (hx : 0 < X) (j : ℕ) :
    (∫ t, ‖deriv (sharpCut X j) t‖) ≤ 2 * step₁ := by
  have hi (a : ℝ) : Integrable (deriv (edgeUp X a)) :=
    ((edge_smooth _ _).continuous_deriv (by norm_num)).integrable_of_hasCompactSupport
      (edge_deriv_compact hx _)
  rw [sharp_diff₁]
  exact (minus_l1 (hi _) (hi _)).trans_eq (by rw [edge_integral hx,edge_integral hx,two_mul])

theorem sharp_d2_l1 (hx : 0 < X) (j : ℕ) :
    (∫ t, ‖deriv (deriv (sharpCut X j)) t‖) ≤ 16 * X * step₂ := by
  have hi (a : ℝ) : Integrable (deriv (deriv (edgeUp X a))) :=
    ((smooth_once (edge_smooth _ _)).continuous_deriv le_rfl).integrable_of_hasCompactSupport
      (edge_deriv_compact hx _).deriv
  rw [sharp_diff₂]
  exact (minus_l1 (hi _) (hi _)).trans_eq (by rw [edge_integral₂ hx,edge_integral₂ hx]; ring)
end
end PrimeVariance.DensityProof
