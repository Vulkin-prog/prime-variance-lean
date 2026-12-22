module

public import ProofNotes.ConductorMany
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An individual version of Corollary 12.2 with simultaneous lower bounds -/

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

open Mixed MeasureTheory
variable {α β γ ξ : ℝ}

variable {G : Finset (ℕ → ℝ)}

/-- A growing collection is selected before the characters are summed.
The lower envelope is common to all weights on this collection. -/
def conclusions (f : ℝ → ℂ) (X a t c C ε : ℝ) (G : Finset (ℕ → ℝ)) (F : Finset (DC q)) :=
  let M := (F.card:ℝ)
  let N := scale f X
  0 < M ∧ (∑ χ ∈ F, jointError f X G χ^2) ≤ ε^2*M*N^2 ∧
  (a/√C)*M*N ≤ ∑ χ ∈ F, lower f X G χ ∧
  (∑ χ ∈ F, upper f X G χ) ≤ (√C + ε)*M*N ∧
  (c/C^2)*M ≤ ((F.filter fun χ =>
    t*N ≤ ‖AtOne.weighted f X q χ‖ ∧ ∀ g ∈ G, t*N ≤ ‖twistAt f X g χ‖).card:ℝ)

theorem simultaneous (hx : 1 < X) (hC : 1 ≤ C) (hε : 0 < ε) (he : 0 < energyOn 2 f)
    (ht : 0 ≤ t₀) (hb : t₀ < b)
    (ha : a ≤ b^2) (hc : c ≤ (b^((4:ℝ)/3)-t₀^((4:ℝ)/3))^3)
    (h : estimates f X b C ε G F) : conclusions f X a t₀ c C ε G F := by
  obtain ⟨hm,hr,hh,hv⟩ := h
  have hn := scale_pos he hx
  have hb' := ht.trans_lt hb
  have hC' := zero_lt_one.trans_le hC
  have hw : (∑ χ ∈ F, lower f X G χ^2) ≤ C*F.card*scale f X^2 :=
    (sum_le_sum (s := F) (fun χ _ => pow_le_pow_left₀ (lower_nonneg f X G χ)
      (central f X G χ).1 2)).trans hv
  refine ⟨hm,hr,?_,?_,?_⟩
  · have hh' : b^((4:ℝ)/3)*F.card*scale f X^((4:ℝ)/3) ≤ ∑ χ ∈ F, lower f X G χ^((4:ℝ)/3) := by
      rw [Real.mul_rpow hb'.le hn.le] at hh
      exact (le_of_eq (by ring)).trans hh
    have hi := Fractional.interpolate_lower (fun _ _ => lower_nonneg _ _ _ _) hm hn
      (by positivity) hC' hh' hw
    rw [Fractional.power_four hb'.le,Real.sqrt_div (by positivity),show b^4 = (b^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)] at hi
    exact le_trans (by gcongr) hi
  · unfold target at hv
    have i₁ := first_upper hm hn le_rfl hC'.le hv
    have i₂ := first_upper hm hn le_rfl (sq_nonneg _) hr
    rw [Real.sqrt_sq hε.le] at i₂
    simp only [upper,sum_add_distrib]
    apply (add_le_add i₁ i₂).trans_eq
    ring
  · apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (sq_nonneg C)) hm.le).trans
    apply (mass_above (fun _ _ => lower_nonneg _ _ _ _) hm hn le_rfl hC' ht hb.le hh hw).trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro χ hχ
    obtain ⟨hu,hl⟩ := mem_filter.mp hχ
    exact mem_filter.mpr ⟨hu,hl.trans (central f X G χ).1,fun _ hg =>
      hl.trans (envelopes f X hg χ).1⟩

/-- A common set of primitive characters works at each single eligible
modulus, for a list of up to (log X)^α choices. The constant C does
not depend on the weight f, though the threshold on X may. -/
theorem individual_simultaneous (ha : 0 ≤ α) (ha' : α < 1) (hr : α < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : ℝ → ℂ}, BoundedVariationOn f (Set.Icc 0 2) → 0 < energyOn 2 f →
      ∀ {a t c ε : ℝ}, a < limit^2 → 0 ≤ t → t < limit → c < fraction t → 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
        X/(Real.log X)^(1-ρ) ≤ (q:ℝ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ, ∀ {G},
        admissibleList G X α → conclusions f X a t c C ε G (family q σ) := by
  obtain ⟨C,hC,h⟩ := many_third ha ha' hr
  refine ⟨C,hC,?_⟩
  intro f hf he a t c ε ha ht ht' hc hε
  obtain ⟨b,η,hb,hb',hb'',hη,h₁,_,h₃⟩ := parameters ha hε ht' hc
  have ha' : a ≤ b^2 := by
    have hi := div_le_self (pow_nonneg hb.le 4) (by linarith : 1 ≤ 1+η)
    have hw := h₁.trans (Real.sqrt_le_sqrt hi)
    rwa [show b^4 = (b^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)] at hw
  have hc' : c ≤ (b^((4:ℝ)/3)-t^((4:ℝ)/3))^3 :=
    h₃.trans (div_le_self (pow_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ht hb'.le
      (by norm_num))) 3) (one_le_pow₀ (by linarith)))
  filter_upwards [h hf he hb hb'' hε,eventually_gt_atTop 1] with X hu hx q hq hl hq' h4 σ G hG
  have hp := Real.log_pos hx
  exact simultaneous hx hC hε he ht hb' ha' hc'
    (hu ((div_le_iff₀ (by positivity)).mp hl) hq' h4 σ hG)

/-- The single-modulus version for the exact sum Aχ(f) in the paper. -/
theorem at_one_modulus (hr : 0 < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : ℝ → ℂ}, BoundedVariationOn f (Set.Icc 0 2) → 0 < energyOn 2 f →
      ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
        X/(Real.log X)^(1-ρ) ≤ (q:ℝ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ,
        let F := family q σ
        let M := (F.card:ℝ)
        let N := scale f X
        let v := fun χ : DC q => ‖primeSum f 0 X 2 χ‖
        0 < M ∧ (M*N)/(6*√C) ≤ ∑ χ ∈ F, v χ ∧ (∑ χ ∈ F, v χ) ≤ (√C+1)*M*N ∧
          M/(64*C^2) ≤ ((F.filter fun χ => N/8 ≤ v χ).card:ℝ) := by
  obtain ⟨C,hC,h⟩ := individual_simultaneous (le_refl 0) zero_lt_one hr
  refine ⟨C,hC,?_⟩
  intro f hf he
  filter_upwards [h hf he sixth (by norm_num) eighth sixty_fourth zero_lt_one]
    with X ht q hq hl hu h4 σ
  have hG : admissibleList ∅ X 0 := by simp [admissibleList]
  obtain ⟨hm,_,hl',hu',ht'⟩ := ht hl hu h4 σ hG
  simp only [lower,upper,jointError,sum_empty,Real.sqrt_zero,sub_zero,max_eq_right (norm_nonneg _),
    add_zero,notMem_empty,false_implies,implies_true,and_true] at hl' hu' ht'
  rw [show 1/8*scale f X=scale f X/8 by ring] at ht'
  exact ⟨hm,(le_of_eq (by ring)).trans hl',hu',(le_of_eq (by ring)).trans ht'⟩

end
end PrimeVariance.ConductorSieve
