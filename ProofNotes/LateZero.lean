module

public import ProofNotes.LateDirections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exponent two for the full ball cannot be increased -/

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

variable {V : Finset ℝ} {a₀ b₀ : ℝ} {k : ℕ}

def cancelCoeff (X : ℝ) (k : ℕ) (g : ℕ → ℝ) : ℂ :=
  let c := (2*Real.log X/(k:ℝ):ℝ)
  if (1+width X/2)*Real.log 2 < g 2 then -(c:ℂ) else (c:ℂ)

theorem cancel_size (hx : 2 ≤ X) (hv : (V:Set ℝ) ⊆ Set.Icc 0 (width X/4))
    (hk : 8*(Real.log X)^2 ≤ V.card) :
    ∑ g ∈ directionSet X V, ‖cancelCoeff X V.card g‖^2 ≤ 1 := by
  have ht := Real.log_pos (show 1 < X by linarith)
  have hc : (0:ℝ) < V.card := lt_of_lt_of_le (by positivity) hk
  let c := 2*Real.log X/(V.card:ℝ)
  have he (g : ℕ → ℝ) : ‖cancelCoeff X V.card g‖^2 = c^2 := by
    unfold cancelCoeff c
    split_ifs <;> simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  rw [sum_congr rfl (fun g _ => he g),sum_const,nsmul_eq_mul,directionSet,
    card_image_of_injOn (directions_inj hx hv),card_product,card_univ,Fintype.card_bool]
  push_cast
  unfold c
  field_simp
  linarith

theorem signs_cancel (hx : 2 ≤ X) (hs : a₀ ∈ Set.Icc 0 (width X/4))
    (hn : (n:ℝ) ≤ X) (k : ℕ) :
    (∑ b : Bool, cancelCoeff X k (direction X (a₀,b)) *
      ((direction X (a₀,b) n:ℂ) - ↑(Λ n))) = -(Λ n:ℂ)/k := by
  have ht := Real.log_pos (show 1 < X by linarith)
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hp : 0 < width X := by unfold width; positivity
  have h₁ : (1+width X/2)*Real.log 2 < direction X (a₀,true) 2 := by
    rw [direction_two hx,mul_comm]
    exact mul_lt_mul_of_pos_left (by simp [slope]; linarith [hs.1]) hl
  have h₂ : ¬(1+width X/2)*Real.log 2 < direction X (a₀,false) 2 := by
    rw [direction_two hx,mul_comm,not_lt]
    exact mul_le_mul_of_nonneg_left (by simp [slope]; linarith [hs.2]) hl.le
  rw [Fintype.sum_bool]
  have hi := congrArg Complex.ofReal (direction_difference hn a₀)
  rw [Complex.ofReal_sub,Complex.ofReal_mul] at hi
  simp only [cancelCoeff,ite_eq_left h₁,ite_eq_right h₂]
  rw [sub_eq_iff_eq_add.mp hi]
  have he : 2*(Real.log X:ℂ)*(width X:ℂ) = 1 := by
    exact_mod_cast (show 2*Real.log X*width X = 1 by rw [width]; field_simp)
  push_cast
  linear_combination - (↑(Λ n)/(k:ℂ)) * he

theorem cancel_pointwise (hx : 2 ≤ X) (hv : (V:Set ℝ) ⊆ Set.Icc 0 (width X/4))
    (hk : 0 < V.card) (hn : (n:ℝ) ≤ X) :
    mixture (directionSet X V) (cancelCoeff X V.card) n = 0 := by
  rw [mixture,directionSet,sum_image (directions_inj hx hv),sum_product]
  rw [sum_congr rfl (fun s hs => signs_cancel hx (hv hs) hn V.card),sum_const,nsmul_eq_mul]
  have hi : (V.card:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  ring

theorem vanish_on_unit {r₀ : (ℕ → ℝ) → ℂ} (hx : 0 < X)
    (hr : ∀ n : ℕ, (n:ℝ) ≤ X → mixture G r₀ n = 0) (χ : DC q) :
    ballTwist Exc.unitCut X G r₀ χ = 0 := by
  rw [ballTwist,evalSum]
  refine sum_eq_zero fun n _ => ?_
  by_cases hn : (n:ℝ) ≤ X
  · rw [hr n hn,zero_mul,zero_mul]
  · have hb : ¬ (n:ℝ)/X ≤ 1 := by rwa [div_le_iff₀ hx,one_mul]
    rw [sample,sub_zero,Exc.unitCut,ite_eq_right hb,mul_zero,zero_mul]

/-- Every pair differs by the same positive multiple of Λ on the support.
All the weights are already distinct at the prime 2. -/
theorem vanishing_list (hx : 2 ≤ X) (hL : 1 ≤ Real.log X) (hk : 8*(Real.log X)^2 ≤ k) :
    ∃ G : Finset (ℕ → ℝ), G.card = 2*k ∧ Set.InjOn (fun g : ℕ → ℝ => g 2) ↑G ∧
      (∀ g ∈ G, PrimeWeights 0 (2*X) g) ∧ ∃ r : (ℕ → ℝ) → ℂ,
        (∑ g ∈ G, ‖r g‖^2 ≤ 1) ∧ (∀ n : ℕ, (n:ℝ) ≤ X → mixture G r n = 0) ∧
        ∀ {q : ℕ}, ∀ χ : DC q, ballTwist Exc.unitCut X G r χ = 0 := by
  have hp := Real.log_pos (show 1 < X by linarith)
  have hw : 0 < width X/4 := by unfold width; positivity
  obtain ⟨V,hv,hk'⟩ := (Set.Icc_infinite hw).exists_subset_card_eq k
  subst k
  have hc : 0 < V.card := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hk)
  obtain ⟨h₁,h₂,h₃⟩ := direction_properties hx hL hv
  have hi (n : ℕ) (hn : (n:ℝ) ≤ X) := cancel_pointwise hx hv hc hn
  exact ⟨_,h₁,h₂,h₃,cancelCoeff X V.card,cancel_size hx hv hk,hi,
    fun χ => vanish_on_unit (by linarith) hi χ⟩

def emptyBall (G : Finset (ℕ → ℝ)) (X : ℝ) :=
  ∀ {q : ℕ}, ∀ χ : DC q, ∀ {t : ℝ}, 0 < t → ¬successful Exc.unitCut X t G χ

theorem no_large_character (hx : 2 ≤ X) (hL : 1 ≤ Real.log X) :
    ∃ G : Finset (ℕ → ℝ), (G.card:ℝ) < 16*(Real.log X)^2+2 ∧
      Set.InjOn (fun g : ℕ → ℝ => g 2) ↑G ∧ (∀ g ∈ G, PrimeWeights 0 (2*X) g) ∧
        emptyBall G X := by
  obtain ⟨G,he,hi,hg,r,hr,_,h₀⟩ := vanishing_list hx hL (Nat.le_ceil _)
  refine ⟨G,?_,hi,hg,?_⟩
  · rw [he,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*(Real.log X)^2)]
  · intro q χ t ht hs
    have hh := hs r hr
    rw [h₀,norm_zero] at hh
    exact (mul_pos ht (scale_pos (by rw [Exc.unitCut_energy]; norm_num)
      (by linarith : 1 < X))).not_ge hh

/-- This obstruction applies to the whole ball, without asserting an
upper limit for the original uncombined list. -/
theorem obstruction (ha : 2 < α) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∃ G : Finset (ℕ → ℝ), (G.card:ℝ) ≤ δ*(Real.log X)^α ∧
      Set.InjOn (fun g : ℕ → ℝ => g 2) ↑G ∧ (∀ g ∈ G, PrimeWeights 0 (2*X) g) ∧
        emptyBall G X := by
  filter_upwards [Real.tendsto_log_atTop.eventually
    ((tendsto_rpow_atTop (sub_pos.mpr ha)).eventually (eventually_ge_atTop (18/δ))),
    eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with X h hx hl
  obtain ⟨G,hG,hg⟩ := no_large_character hx hl
  refine ⟨G,hG.le.trans ?_,hg⟩
  rw [Real.rpow_sub (zero_lt_one.trans_le hl),Real.rpow_two,
    div_le_div_iff₀ hδ (by positivity)] at h
  nlinarith

end
end PrimeVariance.ConductorSieve
