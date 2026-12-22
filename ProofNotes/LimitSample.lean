module

public import ProofNotes.StableThird
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint four-thirds lower bound for three prime statistics at one modulus -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.AtOne
@[expose] public section

open Mixed Fractional Unweighted
variable {q d k n : ℕ} {σ : Sign} {X Y K H T R L C M D E b c a u v t y Z ρ η δ ε κ : ℝ}
variable {f : ℝ → ℂ}

open Endpoints
variable {F : Finset (DC q)} {G : Sums}

theorem min_nonneg (X : ℝ) (q : ℕ) (χ : DC q) : 0 ≤ smallest X q χ :=
  le_min (norm_nonneg _) (le_min (norm_nonneg _) (norm_nonneg _))

theorem min_gap (X : ℝ) (q : ℕ) (χ : DC q) :
    ‖psi X q χ‖ ≤ smallest X q χ + discrepancy X q χ := by
  have ht := norm_le_norm_add_norm_sub (theta X q χ) (psi X q χ)
  have hc := norm_le_norm_add_norm_sub (count X q χ) (psi X q χ)
  rw [norm_sub_rev] at ht hc
  rw [smallest,discrepancy,← min_add_add_right,← min_add_add_right]
  exact le_min (le_add_of_nonneg_right (by positivity)) (le_min
    (by linarith [norm_nonneg (psi X q χ - count X q χ)])
    (by linarith [norm_nonneg (psi X q χ - theta X q χ)]))

theorem max_gap (X : ℝ) (q : ℕ) (χ : DC q) :
    largest X q χ ≤ ‖psi X q χ‖ + discrepancy X q χ := by
  have ht := norm_le_norm_add_norm_sub (psi X q χ) (theta X q χ)
  have hc := norm_le_norm_add_norm_sub (psi X q χ) (count X q χ)
  rw [largest,discrepancy]
  exact max_le (le_add_of_nonneg_right (by positivity)) (max_le
    (by linarith [norm_nonneg (psi X q χ - count X q χ)])
    (by linarith [norm_nonneg (psi X q χ - theta X q χ)]))

/-- The gap between the three complex statistics is small on the same
scale on which their common absolute value has a large four-thirds moment. -/
theorem joint_control (hd : 0 < ρ) (hb : 0 < b) (hb' : b < limit) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      X ≤ q*(Real.log X)^(1-ρ) → (q:ℝ) ≤ X → ∀ {F : Finset (DC q)} {M}, selection q X ρ F M →
      0 < M ∧ (F.card:ℝ) ≤ M ∧
      M*(b*normalizer X)^((4:ℝ)/3) ≤ ∑ χ ∈ F, smallest X q χ^((4:ℝ)/3) ∧
      (∑ χ ∈ F, ‖psi X q χ‖^2) ≤ (1+ε)*M*normalizer X^2 ∧
      (∑ χ ∈ F, discrepancy X q χ^2) ≤ ε^2*M*normalizer X^2 := by
  let t := (limit-b)/2
  have ht : 0 < t := half_pos (sub_pos.mpr hb')
  let η := min ε (min (t^2/32) (ε^2/32))
  have hη : 0 < η := by unfold η; positivity
  have h₀ : η ≤ ε := min_le_left _ _
  have h₁ : 32*η ≤ t^2 := by
    linarith [show η ≤ t^2/32 from (min_le_right _ _).trans (min_le_left _ _)]
  have h₂ : 32*η ≤ ε^2 := by
    linarith [show η ≤ ε^2/32 from (min_le_right _ _).trans (min_le_right _ _)]
  have hi : b+t < limit := by unfold t; linarith
  filter_upwards [fourthirds_top (psi_signs le_rfl) (psi_primitive le_rfl) zero_lt_one hd
    (add_pos hb ht) hi,initial_close hd hη,enough hd,selected_size hd,eventually_gt_atTop 1]
    with X h ha hq hs hx q _ hl hu F M hF
  have hn := normalizer_pos hx
  obtain ⟨hm,hc⟩ := hs (hq hl) hl hF
  have hh := h hl hu hF.weaken
  rw [Real.sqrt_one,mul_one] at hh
  obtain ⟨hv,hr⟩ := ha (hq hl) hl hu hF
  refine ⟨hm,hc,?_,hv.trans (by gcongr),hr.trans (by gcongr)⟩
  apply stable_third (fun _ _ => norm_nonneg _) (fun _ _ => min_nonneg _ _ _)
    (r := discrepancy X q) (fun _ _ => by unfold discrepancy; positivity)
    (fun _ _ => min_gap _ _ _) hm hn hc hb ht.le hh
  exact hr.trans (by gcongr)

end
end PrimeVariance.AtOne
