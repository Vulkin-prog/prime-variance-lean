module

public import ProofNotes.ConductorInitial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A first moment at every eligible primitive modulus near the length -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open Endpoints AtOne
variable {z : ℕ → ℂ} {g h : ℕ → ℝ} {F : Finset (DC q)} {t₀ : ℝ} {f : ℝ → ℂ}

/-- The arithmetic restriction on 2^ω(q) is absent. A fixed factor
in the second moment is harmless for the four-thirds estimate. -/
theorem common_third (hr : 0 < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {b ε : ℝ}, 0 < b → b < limit → 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
        X ≤ q*(Real.log X)^(1-ρ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ,
        let F := family q σ
        let M := (F.card:ℝ)
        bounded X C ε q F M ∧
        M*(b*normalizer X)^((4:ℝ)/3) ≤ ∑ χ ∈ F, smallest X q χ^((4:ℝ)/3) := by
  obtain ⟨C,hC,h⟩ := primitive_control hr
  refine ⟨C,hC,?_⟩
  intro b ε hb hb' he
  let y := (limit-b)/2
  have hy : 0 < y := half_pos (sub_pos.mpr hb')
  have hi : b+y < limit := by unfold y; linarith
  have hη := lt_min he hy
  filter_upwards [fourthirds_top (psi_signs le_rfl) (psi_primitive le_rfl) zero_lt_one hr
    (add_pos hb hy) hi,h hη,eventually_gt_atTop 1] with X ht ha hx q hq hl hu h4 σ
  have hn := normalizer_pos hx
  obtain ⟨hm,hs,hv,hg⟩ := ha hl hu h4 σ
  have hh := ht hl hu (F := family q σ) ⟨σ,Or.inr ⟨rfl,rfl,h4⟩⟩
  rw [Real.sqrt_one,mul_one] at hh
  have hl' : min ε y ≤ ε := min_le_left _ _
  have hu' : min ε y ≤ y := min_le_right _ _
  refine ⟨⟨hm,hs,hv,hg.trans (by gcongr)⟩,?_⟩
  apply stable_third (fun _ _ => norm_nonneg _) (fun _ _ => min_nonneg _ _ _)
    (r := discrepancy X q) (fun _ _ => by unfold discrepancy; positivity)
    (fun _ _ => min_gap _ _ _) hm hn hs hb hy.le hh
  exact hg.trans (by gcongr)

theorem extraction (hx : 1 < X) (hC : 1 ≤ C) (ht : 0 ≤ t₀) (hb : t₀ < b)
    (ha : a ≤ b^2) (hc : c ≤ (b^((4:ℝ)/3)-t₀^((4:ℝ)/3))^3)
    (h : bounded X C ε q F M)
    (hh : M*(b*normalizer X)^((4:ℝ)/3) ≤ ∑ χ ∈ F, smallest X q χ^((4:ℝ)/3)) :
    laws X (a/√C) (√C + |ε| - 1) t₀ (c/C^2) q F M := by
  obtain ⟨hm,hs,hv,hr⟩ := h
  have hn := normalizer_pos hx
  have hb' := ht.trans_lt hb
  have hC' := zero_lt_one.trans_le hC
  have hw : (∑ χ ∈ F, smallest X q χ^2) ≤ C*M*normalizer X^2 :=
    (sum_le_sum (s := F) (fun χ _ => pow_le_pow_left₀ (min_nonneg X q χ)
      (min_le_left _ _) 2)).trans hv
  refine ⟨hm,hs,?_,?_,?_⟩
  · have hh' : b^((4:ℝ)/3)*M*normalizer X^((4:ℝ)/3) ≤ ∑ χ ∈ F, smallest X q χ^((4:ℝ)/3) := by
      rw [Real.mul_rpow hb'.le hn.le] at hh
      exact (le_of_eq (by ring)).trans hh
    have hi := Fractional.interpolate_lower (fun _ _ => min_nonneg _ _ _) hm hn
      (by positivity) hC' hh' hw
    rw [Fractional.power_four hb'.le,Real.sqrt_div (by positivity),show b^4 = (b^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)] at hi
    exact le_trans (by gcongr) hi
  · have i₁ := first_upper hm hn hs hC'.le hv
    have i₂ := first_upper hm hn hs (sq_nonneg _) hr
    rw [Real.sqrt_sq_eq_abs] at i₂
    apply (sum_le_sum (s := F) (fun χ _ => max_gap X q χ)).trans
    rw [sum_add_distrib]
    apply (add_le_add i₁ i₂).trans_eq
    ring
  · exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (sq_nonneg _)) hm.le).trans
      (mass_above (fun _ _ => min_nonneg _ _ _) hm hn hs hC' ht hb.le hh hw)

/-- A common first moment for the three prime sums on the primitive
characters of each sign at every eligible modulus in the logarithmic range.
Here 1 + (√C + ε - 1) = √C + ε is the upper coefficient. -/
theorem every_primitive (hr : 0 < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a ε t c : ℝ}, a < limit^2 → 0 < ε → 0 ≤ t → t < limit →
      c < fraction t →
      ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
        X/(Real.log X)^(1-ρ) ≤ (q:ℝ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ,
        laws X (a/√C) (√C+ε-1) t (c/C^2) q (family q σ) (family q σ).card := by
  obtain ⟨C,hC,h⟩ := common_third hr
  refine ⟨C,hC,?_⟩
  intro a ε t c ha he ht ht' hc
  obtain ⟨b,η,hb,hb',hb'',hη,h₁,_,h₃⟩ := parameters ha he ht' hc
  have ha' : a ≤ b^2 := by
    have hi := div_le_self (pow_nonneg hb.le 4) (by linarith : 1 ≤ 1+η)
    have hw := h₁.trans (Real.sqrt_le_sqrt hi)
    rwa [show b^4 = (b^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)] at hw
  have hc' : c ≤ (b^((4:ℝ)/3)-t^((4:ℝ)/3))^3 :=
    h₃.trans (div_le_self (pow_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ht hb'.le
      (by norm_num))) 3) (one_le_pow₀ (by linarith)))
  filter_upwards [h hb hb'' he,eventually_gt_atTop 1] with X hu hx q hq hl hq' h4 σ
  have hp := Real.log_pos hx
  obtain ⟨hi,hj⟩ := hu ((div_le_iff₀ (by positivity)).mp hl) hq' h4 σ
  simpa only [abs_of_pos he] using extraction hx hC ht hb' ha' hc' hi hj

theorem primitive_example (hr : 0 < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      X/(Real.log X)^(1-ρ) ≤ (q:ℝ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ,
      let F := family q σ
      let M := (F.card:ℝ)
      0 < M ∧ (M*normalizer X)/(6*√C) ≤ ∑ χ ∈ F, smallest X q χ ∧
        M/(64*C^2) ≤ ((F.filter fun χ => normalizer X/8 ≤ smallest X q χ).card:ℝ) := by
  obtain ⟨C,hC,h⟩ := every_primitive hr
  refine ⟨C,hC,?_⟩
  filter_upwards [h sixth zero_lt_one (by norm_num) eighth sixty_fourth]
    with X ht q hq hl hu h4 σ
  obtain ⟨hp,_,hm,_,hc⟩ := ht hl hu h4 σ
  rw [show 1/8*normalizer X=normalizer X/8 by ring] at hc
  exact ⟨hp,(le_of_eq (by ring)).trans hm,(le_of_eq (by ring)).trans hc⟩

end
end PrimeVariance.ConductorSieve
