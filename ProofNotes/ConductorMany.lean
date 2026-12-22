module

public import ProofNotes.ConductorScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One lower bound shared by all the weights in a finite list -/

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

def admissibleList (G : Finset (ℕ → ℝ)) (X α : ℝ) :=
  (G.card:ℝ) ≤ (Real.log X)^α ∧ ∀ g ∈ G, PrimeWeights 0 (2*X) g

def jointError (f : ℝ → ℂ) (X : ℝ) (G : Finset (ℕ → ℝ)) (χ : DC q) :=
  √(∑ g ∈ G, diff f X g χ^2)

def lower (f : ℝ → ℂ) (X : ℝ) (G : Finset (ℕ → ℝ)) (χ : DC q) :=
  max 0 (‖AtOne.weighted f X q χ‖ - jointError f X G χ)

def upper (f : ℝ → ℂ) (X : ℝ) (G : Finset (ℕ → ℝ)) (χ : DC q) :=
  ‖AtOne.weighted f X q χ‖ + jointError f X G χ

theorem error_nonneg (f : ℝ → ℂ) (X : ℝ) (G : Finset (ℕ → ℝ)) (χ : DC q) :
    0 ≤ jointError f X G χ := Real.sqrt_nonneg _

theorem lower_nonneg (f : ℝ → ℂ) (X : ℝ) (G : Finset (ℕ → ℝ)) (χ : DC q) :
    0 ≤ lower f X G χ := le_max_left _ _

theorem central (f : ℝ → ℂ) (X : ℝ) (G : Finset (ℕ → ℝ)) (χ : DC q) :
    lower f X G χ ≤ ‖AtOne.weighted f X q χ‖ ∧
    ‖AtOne.weighted f X q χ‖ ≤ upper f X G χ :=
  ⟨max_le (norm_nonneg _) (sub_le_self _ (error_nonneg f X G χ)),
    le_add_of_nonneg_right (error_nonneg f X G χ)⟩

theorem envelopes (f : ℝ → ℂ) (X : ℝ) (hg : g ∈ G) (χ : DC q) :
    lower f X G χ ≤ ‖twistAt f X g χ‖ ∧ ‖twistAt f X g χ‖ ≤ upper f X G χ := by
  have hh : diff f X g χ ≤ jointError f X G χ := by
    have hu := single_le_sum (s := G) (f := fun h => diff f X h χ^2)
      (fun _ _ => sq_nonneg _) hg
    unfold jointError
    exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).ge.trans (Real.sqrt_le_sqrt hu))
  have hi := norm_le_norm_add_norm_sub (twistAt f X g χ) (AtOne.weighted f X q χ)
  rw [norm_sub_rev] at hi
  refine ⟨max_le (norm_nonneg _) (sub_le_iff_le_add.mpr
    (hi.trans (add_le_add le_rfl hh))),?_⟩
  exact (norm_le_norm_add_norm_sub (AtOne.weighted f X q χ) (twistAt f X g χ)).trans
    (add_le_add le_rfl hh)

theorem joint_sum (hG : admissibleList G X α)
    (hh : ∀ {g}, PrimeWeights 0 (2*X) g →
      (Real.log X)^α * (∑ χ ∈ F, diff f X g χ^2) ≤ E) (hE : 0 ≤ E) :
    ∑ χ ∈ F, jointError f X G χ^2 ≤ E := by
  simp only [jointError,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  rw [sum_comm]
  rcases G.eq_empty_or_nonempty with h|⟨g,hg⟩
  · simpa only [h,sum_empty] using hE
  have hL : 0 < (Real.log X)^α := (Nat.cast_pos.mpr (card_pos.mpr ⟨g,hg⟩)).trans_le hG.1
  apply le_of_mul_le_mul_left _ hL
  rw [mul_sum]
  have hi := sum_le_card_nsmul G (fun h => (Real.log X)^α * ∑ χ ∈ F, diff f X h χ^2)
    E (fun h hm => hh (hG.2 h hm))
  rw [nsmul_eq_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right hG.1 hE)

def estimates (f : ℝ → ℂ) (X b C ε : ℝ) (G : Finset (ℕ → ℝ)) (F : Finset (DC q)) :=
  let M := (F.card:ℝ)
  let N := scale f X
  0 < M ∧ (∑ χ ∈ F, jointError f X G χ^2) ≤ ε^2*M*N^2 ∧
  M*(b*N)^((4:ℝ)/3) ≤ ∑ χ ∈ F, lower f X G χ^((4:ℝ)/3) ∧
  target f X q F ≤ C*M*N^2

theorem many_third (ha : 0 ≤ α) (ha' : α < 1) (hr : α < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : ℝ → ℂ}, BoundedVariationOn f (Set.Icc 0 2) → 0 < energyOn 2 f →
      ∀ {b ε : ℝ}, 0 < b → b < limit → 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], X ≤ q*(Real.log X)^(1-ρ) → (q:ℝ) ≤ X →
        q%4 ≠ 2 → ∀ σ, ∀ {G}, admissibleList G X α →
          estimates f X b C ε G (family q σ) := by
  obtain ⟨C,hC,h⟩ := uniform_weight ha ha' hr
  refine ⟨C,hC,?_⟩
  intro f hf he b ε hb hb' hε
  let y := (limit-b)/2
  have hy : 0 < y := half_pos (sub_pos.mpr hb')
  have hi : b+y < limit := by unfold y; linarith
  have hη := lt_min hε hy
  filter_upwards [fourthirds_top (weighted_signs le_rfl hf) (weighted_primitive le_rfl hf)
    he (ha.trans_lt hr) (add_pos hb hy) hi,h hf he hη,eventually_gt_atTop 1]
    with X ht ha' hx q hq hl hu h4 σ G hG
  have hn := scale_pos he hx
  obtain ⟨hm,hv,hg⟩ := ha' hl hu h4 σ
  have hh := ht hl hu (F := family q σ) ⟨σ,Or.inr ⟨rfl,rfl,h4⟩⟩
  rw [mul_assoc (b+y)] at hh
  have he' : min ε y ≤ ε := min_le_left _ _
  have hy' : min ε y ≤ y := min_le_right _ _
  have hi' := joint_sum hG hg (by positivity)
  have hdom (χ : DC q) (_ : χ ∈ family q σ) :
      ‖AtOne.weighted f X q χ‖ ≤ lower f X G χ + jointError f X G χ :=
    sub_le_iff_le_add.mp (le_max_right _ _)
  refine ⟨hm,hi'.trans (by gcongr),?_,hv⟩
  apply stable_third (fun _ _ => norm_nonneg _) (fun _ _ => lower_nonneg _ _ _ _)
    (fun _ _ => error_nonneg _ _ _ _) hdom hm hn le_rfl hb hy.le hh
  exact hi'.trans (by gcongr)

end
end PrimeVariance.ConductorSieve
