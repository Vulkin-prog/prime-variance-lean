module

public import ProofNotes.LateLists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Envelopes for a ball of complex perturbations -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open Endpoints Mixed Unweighted
variable {x : ℝ} {a₁ a₂ z : ℕ → ℂ} {g h : ℕ → ℝ} {S : Finset ℕ}

open AtOne MeasureTheory
variable {F : Finset (DC q)} {t₀ α β : ℝ} {f : ℝ → ℂ} {G : Finset (ℕ → ℝ)}

variable {r₀ : (ℕ → ℝ) → ℂ}

/-- The basis vectors are the changes g − Λ. -/
def mixture (G : Finset (ℕ → ℝ)) (r : (ℕ → ℝ) → ℂ) (n : ℕ) : ℂ :=
  ↑(Λ n) + ∑ g ∈ G, r g * ((g n:ℂ) - ↑(Λ n))

def ballTwist (f : ℝ → ℂ) (X : ℝ) (G : Finset (ℕ → ℝ)) (r : (ℕ → ℝ) → ℂ) (χ : DC q) :=
  evalSum (interval 0 (2*X)) (fun n => mixture G r n * sample f 0 X n) χ

theorem affine_twist (f : ℝ → ℂ) (X : ℝ) (G : Finset (ℕ → ℝ)) (r : (ℕ → ℝ) → ℂ)
    (χ : DC q) :
    ballTwist f X G r χ - AtOne.weighted f X q χ =
      ∑ g ∈ G, r g*(twistAt f X g χ - AtOne.weighted f X q χ) := by
  rw [← twist_mangoldt]
  simp only [ballTwist,evalSum,twistAt,mixture,modulate,add_mul,sum_mul,sum_add_distrib,
    add_sub_cancel_left,← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun g _ => sum_congr rfl fun n _ => by ring

theorem mixture_norm (hr : ∑ g ∈ G, ‖r₀ g‖^2 ≤ 1) (f : ℝ → ℂ) (X : ℝ) (χ : DC q) :
    ‖ballTwist f X G r₀ χ - AtOne.weighted f X q χ‖ ≤ jointError f X G χ := by
  rw [affine_twist]
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,norm_sub_rev (twistAt f X _ χ)]
  apply (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) ((Real.sqrt_le_sqrt hr).trans_eq Real.sqrt_one)

theorem mixture_bounds (hr : ∑ g ∈ G, ‖r₀ g‖^2 ≤ 1) (f : ℝ → ℂ) (X : ℝ) (χ : DC q) :
    lower f X G χ ≤ ‖ballTwist f X G r₀ χ‖ ∧ ‖ballTwist f X G r₀ χ‖ ≤ upper f X G χ := by
  have hh := mixture_norm hr f X χ
  have hi := norm_le_norm_add_norm_sub (twistAt f X vonMangoldt χ) (ballTwist f X G r₀ χ)
  rw [twist_mangoldt] at hi
  have hu := norm_le_norm_add_norm_sub (ballTwist f X G r₀ χ) (AtOne.weighted f X q χ)
  rw [norm_sub_rev] at hu hh
  refine ⟨max_le (norm_nonneg _) (sub_le_iff_le_add.mpr
    (hu.trans (add_le_add le_rfl hh))),?_⟩
  exact hi.trans (add_le_add le_rfl hh)

def successful (f : ℝ → ℂ) (X t : ℝ) (G : Finset (ℕ → ℝ)) (χ : DC q) :=
  ∀ r : (ℕ → ℝ) → ℂ, ∑ g ∈ G, ‖r g‖^2 ≤ 1 → t*scale f X ≤ ‖ballTwist f X G r χ‖

theorem ball_above (hx : 1 < X) (hC : 1 ≤ C) (he : 0 < energyOn 2 f)
    (ht : 0 ≤ t₀) (hb : t₀ < b)
    (hc : c ≤ (b^((4:ℝ)/3)-t₀^((4:ℝ)/3))^3)
    (h : estimates f X b C ε G F) :
    (c/C^2)*F.card ≤ ((F.filter (successful f X t₀ G)).card:ℝ) := by
  obtain ⟨hm,_,hh,hv⟩ := h
  have hn := scale_pos he hx
  have hC' := zero_lt_one.trans_le hC
  have hw : (∑ χ ∈ F, lower f X G χ^2) ≤ C*F.card*scale f X^2 :=
    (sum_le_sum (s := F) (fun χ _ => pow_le_pow_left₀ (lower_nonneg f X G χ)
      (central f X G χ).1 2)).trans hv
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc (sq_nonneg C)) hm.le).trans
  apply (mass_above (fun _ _ => lower_nonneg _ _ _ _) hm hn le_rfl hC' ht hb.le hh hw).trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro χ hχ
  obtain ⟨hu,hl⟩ := mem_filter.mp hχ
  exact mem_filter.mpr ⟨hu,fun _ hr => hl.trans (mixture_bounds hr f X χ).1⟩

def ballResult (ρ C : ℝ) :=
  ∀ {f : ℝ → ℂ}, BoundedVariationOn f (Set.Icc 0 2) → 0 < energyOn 2 f →
      ∀ {a t c ε : ℝ}, a < limit^2 → 0 ≤ t → t < limit → c < fraction t → 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
        X/(Real.log X)^(1-ρ) ≤ (q:ℝ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ, ∀ {G},
        squareList G X δ → conclusions f X a t c C ε G (family q σ) ∧
          (c/C^2)*(family q σ).card ≤ (((family q σ).filter (successful f X t G)).card:ℝ)

theorem ball_result_of_endpoint (hr : 0 < ρ) (hC : 1 ≤ C) (h : atEndpoint ρ C) :
    ballResult ρ C := by
  intro f hf he a t c ε ha ht ht' hc hε
  obtain ⟨b,η,hb,hb',hb'',hη,h₁,_,h₃⟩ := parameters ha hε ht' hc
  have ha' : a ≤ b^2 := by
    have hi := div_le_self (pow_nonneg hb.le 4) (by linarith : 1 ≤ 1+η)
    have hw := h₁.trans (Real.sqrt_le_sqrt hi)
    rwa [show b^4 = (b^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)] at hw
  have hc' : c ≤ (b^((4:ℝ)/3)-t^((4:ℝ)/3))^3 :=
    h₃.trans (div_le_self (pow_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ht hb'.le
      (by norm_num))) 3) (one_le_pow₀ (by linarith)))
  obtain ⟨δ,hδ,hi⟩ := many_square hr h hf he hb hb'' hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hi,eventually_gt_atTop 1] with X hu hx q hq hl hq' h4 σ G hG
  have hp := Real.log_pos hx
  have hw := hu ((div_le_iff₀ (by positivity)).mp hl) hq' h4 σ hG
  exact ⟨simultaneous hx hC hε he ht hb' ha' hc' hw,ball_above hx hC he ht hb' hc' hw⟩

/-- The same set of large characters works for a continuum of
perturbations. Only the list of weights needs to be chosen ahead of time. -/
theorem whole_ball (hr : 0 < ρ) : ∃ C : ℝ, 1 ≤ C ∧ ballResult ρ C := by
  obtain ⟨C,hC,h⟩ := atEndpoint_exists hr
  exact ⟨C,hC,ball_result_of_endpoint hr hC h⟩

end
end PrimeVariance.ConductorSieve
