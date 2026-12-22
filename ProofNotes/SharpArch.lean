module

public import ProofNotes.SharpGamma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The conductor term vanishes and the remaining integral fits in the first slice -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.DensityProof
@[expose] public section

open MeasureTheory Mixed
variable {X Y Z K T A B D M R L a b t x y u v τ β η δ ε θ ν : ℝ}
variable {s : ℂ} {g : ℝ → ℝ} {f : ℝ → ℂ}
variable {i j k l m n q : ℕ}
open Zeta23 Zeta23.ThmE
variable {κ : ℕ} {C : ℝ}

theorem sharp_transform (X : ℝ) (j : ℕ) (s : ℂ) :
    paperFT (sharpTest X j) (gammaOf s) = vertical (sharpCut X j) s := by
  unfold paperFT vertical sharpTest
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Complex.ofReal_mul,Complex.ofReal_exp,mul_comm _ (↑(sharpCut X j t) : ℂ),
    mul_assoc,← Complex.exp_add]
  congr 2
  rw [gammaOf,Complex.ofReal_div,Complex.ofReal_ofNat]
  field_simp
  ring

theorem sharp_transform_real (X : ℝ) (j : ℕ) (t : ℝ) :
    paperFT (sharpTest X j) t = vertical (sharpCut X j) (1/2+Complex.I*t) := by
  rw [← sharp_transform, gammaOf,add_sub_cancel_left,mul_div_cancel_left₀ _ Complex.I_ne_zero]

theorem two_decays (ε t : ℝ) :
    decay ε t * (1+|t|)^(ε/2) = decay (ε/2) t := by
  have ht : 0 < 1+|t| := by positivity
  rw [decay,decay,one_div,one_div, ← Real.rpow_neg ht.le, ← Real.rpow_neg ht.le,
    ← Real.rpow_add ht]
  congr 1
  ring

theorem arch_integrand (hx : 1 ≤ X) (hj : 1 ≤ j) (hu : (j:ℝ) ≤ 2*X)
    (he : 0 < ε) (he' : ε ≤ 1) (t : ℝ)
    (hb : |muq κ 1 t| ≤ B*(1+|t|)^(ε/2)) :
    ‖paperFT (sharpTest X j) t * (muq κ 1 t : ℂ)‖ ≤
      (4*transformCost ε*B*X^(1/2+2*ε))*decay (ε/2) t := by
  let s : ℂ := 1/2+Complex.I*t
  have ha : s.re = 1/2 := by simp [s]
  have hi : s.im = t := by simp [s]
  have h := vertical_decay hx hj hu he he' (by rw [ha]; norm_num : 0 ≤ s.re)
    (by rw [ha]; norm_num)
  rw [ha,hi] at h
  rw [norm_mul,sharp_transform_real,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul h hb (abs_nonneg _) ((norm_nonneg _).trans h)).trans_eq (by
    rw [← two_decays]
    ring)

def edgeIntegral (κ q : ℕ) (X : ℝ) (j : ℕ) : ℂ :=
  ∫ t : ℝ, paperFT (sharpTest X j) t * (muq κ q t : ℂ)

theorem one_parity_arch (hκ : κ ≤ 1) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {X : ℝ}, 1 ≤ X → ∀ {j : ℕ}, 1 ≤ j → (j:ℝ) ≤ 2*X →
      ∀ q : ℕ, ‖edgeIntegral κ q X j‖ ≤ B * X^(1/2+2*ε) := by
  obtain ⟨B,hB,h⟩ := gamma_subpower hκ (half_pos he)
  have hc := transformCost_pos he
  have hi : 0 ≤ ∫ t, decay (ε/2) t := integral_nonneg fun t => (decay_pos _ t).le
  refine ⟨4*transformCost ε*B*(∫ t, decay (ε/2) t),by positivity,?_⟩
  intro X hx j hj hu q
  have hz : sharpTest X j 0 = 0 := by
    rw [sharpTest,sharp_vanish (by linarith) hj le_rfl,mul_zero,Complex.ofReal_zero]
  rw [edgeIntegral,Spectral.remove_conductor (sharpTest_smooth X j)
    (sharpTest_compact hx hj hu) hz hκ]
  refine (norm_integral_le_of_norm_le
    ((decay_integrable (half_pos he)).const_mul (4*transformCost ε*B*X^(1/2+2*ε)))
    (Eventually.of_forall fun t => arch_integrand hx hj hu he he' _ (h t))).trans_eq ?_
  rw [integral_const_mul]
  ring

theorem both_arch (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {X : ℝ}, 1 ≤ X → ∀ {j : ℕ}, 1 ≤ j → (j:ℝ) ≤ 2*X →
      ∀ κ : ℕ, κ ≤ 1 → ∀ q : ℕ, ‖edgeIntegral κ q X j‖ ≤ B * X^(1/2+2*ε) := by
  obtain ⟨B,hB,h⟩ := one_parity_arch (Nat.zero_le _) he he'
  obtain ⟨C,hC,g⟩ := one_parity_arch (le_refl 1) he he'
  refine ⟨max B C,by positivity,?_⟩
  intro X hx j hj hu κ hk q
  have hp := zero_lt_one.trans_le hx
  rcases Nat.eq_zero_or_pos κ with hκ|hκ
  · rw [hκ]
    exact (h hx hj hu q).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [show κ = 1 by omega]
    exact (g hx hj hu q).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end
end PrimeVariance.DensityProof
