module

public import ProofNotes.LateEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A list of size proportional to the square of the logarithm -/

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

theorem twice_range (hx : 1 < X) (hL : 1 ≤ Real.log X)
    (hl : X ≤ q*(Real.log X)^(1-ρ)) :
    2*X ≤ 2*q*(Real.log (2*X))^(1-min ρ 1) := by
  have hp := zero_lt_one.trans hx
  have h₁ := Real.rpow_le_rpow_of_exponent_le hL
    (sub_le_sub_left (min_le_left ρ 1) 1)
  have h₂ := Real.rpow_le_rpow (Real.log_pos hx).le (Real.log_le_log hp
    (show X ≤ 2*X by linarith)) (sub_nonneg.mpr (min_le_right ρ 1))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hl.trans
    (mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity))) (by norm_num)

theorem one_difference (hr : 0 < ρ) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (he : 0 < energyOn 2 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      X ≤ q*(Real.log X)^(1-ρ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ, ∀ {g},
      PrimeWeights 0 (2*X) g →
        (Real.log X)^2*(∑ χ ∈ family q σ, diff f X g χ^2) ≤
          C*(family q σ).card*scale f X^2 := by
  obtain ⟨C,hC,h⟩ := square_saving (lt_min hr zero_lt_one)
  let B := radius f 2
  refine ⟨2*C*B^2/energyOn 2 f+1,by positivity,?_⟩
  have ht : Tendsto (fun X : ℝ => 2*X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually h,large_moduli hr,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop (1:ℝ)]
    with X hs hm hL hx q hq hl hu h4 σ g hw
  have hp := zero_lt_one.trans hx
  have hh := Real.log_pos hx
  have hn := hm hl h4 σ
  have hn' : (0:ℝ) < (family q σ).card := Nat.cast_pos.mpr hn
  have t : Endpoints.Window 0 (2*X) := ⟨le_rfl,by linarith,by nlinarith⟩
  have hz : ∀ n ∈ interval 0 (2*X), ‖sample f 0 X n‖ ≤ B :=
    ((two_grid hx.le).samples hf).sup
  have hi := hs t t.mangoldt hw hz (twice_range hx hL hl) (by linarith) h4 σ hn
  rw [mean,div_le_iff₀ hn'] at hi
  have hl' := Real.log_le_log hp (show X ≤ 2*X by linarith)
  have hh' := div_le_div_of_nonneg_left (show 0 ≤ 2*X by positivity) hh hl'
  apply (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh' (show 0 ≤ C*B^2 by positivity)) hn'.le)
      (sq_nonneg _)).trans
  rw [scale_sq _ hx]
  calc
    _ = (2*C*B^2/energyOn 2 f)*(family q σ).card*(energyOn 2 f*(X*Real.log X)) := by
      field_simp
    _ ≤ _ := by gcongr; linarith

def squareList (G : Finset (ℕ → ℝ)) (X δ : ℝ) :=
  (G.card:ℝ) ≤ δ*(Real.log X)^2 ∧ ∀ g ∈ G, PrimeWeights 0 (2*X) g

theorem list_difference (hr : 0 < ρ) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (he : 0 < energyOn 2 f) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      X ≤ q*(Real.log X)^(1-ρ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ, ∀ {G},
      squareList G X δ → ∑ χ ∈ family q σ, jointError f X G χ^2 ≤
        ε^2*(family q σ).card*scale f X^2 := by
  obtain ⟨C,hC,h⟩ := one_difference hr hf he
  refine ⟨ε^2/C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with X hs hx q hq hl hu h4 σ G hG
  have hp := Real.log_pos hx
  simp only [jointError,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  rw [sum_comm]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  rw [mul_sum]
  have hi := sum_le_card_nsmul G
    (fun g => (Real.log X)^2*(∑ χ ∈ family q σ, diff f X g χ^2))
    (C*(family q σ).card*scale f X^2) (fun g hg => hs hl hu h4 σ (hG.2 g hg))
  rw [nsmul_eq_mul] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_right hG.1 (by positivity)).trans_eq (by field_simp))

def atEndpoint (ρ C : ℝ) :=
  ∀ {f : ℝ → ℂ}, BoundedVariationOn f (Set.Icc 0 2) → 0 < energyOn 2 f →
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      X ≤ q*(Real.log X)^(1-ρ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ,
        0 < ((family q σ).card:ℝ) ∧
        target f X q (family q σ) ≤ C*(family q σ).card*scale f X^2

theorem atEndpoint_exists (hr : 0 < ρ) : ∃ C : ℝ, 1 ≤ C ∧ atEndpoint ρ C := by
  obtain ⟨C,hC,h⟩ := uniform_weight le_rfl zero_lt_one hr
  refine ⟨C,hC,?_⟩
  intro f hf he
  filter_upwards [h hf he zero_lt_one] with X hu q hq hl hs h4 σ
  obtain ⟨hm,hv,_⟩ := hu hl hs h4 σ
  exact ⟨hm,hv⟩

theorem many_square (hr : 0 < ρ) (h : atEndpoint ρ C) :
    ∀ {f : ℝ → ℂ}, BoundedVariationOn f (Set.Icc 0 2) → 0 < energyOn 2 f →
      ∀ {b ε : ℝ}, 0 < b → b < limit → 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], X ≤ q*(Real.log X)^(1-ρ) → (q:ℝ) ≤ X →
        q%4 ≠ 2 → ∀ σ, ∀ {G}, squareList G X δ →
          estimates f X b C ε G (family q σ) := by
  intro f hf he b ε hb hb' hε
  let y := (limit-b)/2
  have hy : 0 < y := half_pos (sub_pos.mpr hb')
  have hi : b+y < limit := by unfold y; linarith
  have hη := lt_min hε hy
  obtain ⟨δ,hδ,hlst⟩ := list_difference hr hf he hη
  refine ⟨δ,hδ,?_⟩
  filter_upwards [fourthirds_top (weighted_signs le_rfl hf) (weighted_primitive le_rfl hf)
    he hr (add_pos hb hy) hi,h hf he,hlst,eventually_gt_atTop 1]
    with X ht ha' hc hx q hq hl hu h4 σ G hG
  have hn := scale_pos he hx
  obtain ⟨hm,hv⟩ := ha' hl hu h4 σ
  have hh := ht hl hu (F := family q σ) ⟨σ,Or.inr ⟨rfl,rfl,h4⟩⟩
  rw [mul_assoc (b+y)] at hh
  have he' : min ε y ≤ ε := min_le_left _ _
  have hy' : min ε y ≤ y := min_le_right _ _
  have hi' := hc hl hu h4 σ hG
  have hdom (χ : DC q) (_ : χ ∈ family q σ) :
      ‖AtOne.weighted f X q χ‖ ≤ lower f X G χ + jointError f X G χ :=
    sub_le_iff_le_add.mp (le_max_right _ _)
  refine ⟨hm,hi'.trans (by gcongr),?_,hv⟩
  apply stable_third (fun _ _ => norm_nonneg _) (fun _ _ => lower_nonneg _ _ _ _)
    (fun _ _ => error_nonneg _ _ _ _) hdom hm hn le_rfl hb hy.le hh
  exact hi'.trans (by gcongr)

end
end PrimeVariance.ConductorSieve
