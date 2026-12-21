module

public import PrimeVariance.BandRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First absolute moment of the complete discrepancy rows -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Sift

open Mixed Exc
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}
variable {v₁ τ ρ ν ℓ₀ α : ℝ} {Λ₀ : ℕ → ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {κ : Type*} {G₀ : Finset κ}

open Vaughan
variable {C₀ D₀ : ArithmeticFunction ℝ}
variable {N₀ u₀ t₀ s₀ h₀ l₀ : ℕ} {U₀ : Finset ℕ} {Q : ℝ} {F₀ : ℝ → ℂ}
variable {z₀ z₁ z₂ : ∀ i : ℕ, DC (i*a) → ℂ}

open Translate

namespace Setup
variable (ob : Setup X P₀ P Q A K W₀ I b F₀ Φ)
include ob
variable (rr : Grouped X Q d U₀)
include rr

theorem all_bands (he : e ∈ d.divisors) (hu : u₀ ∈ locals e) (ha : a ∈ e.divisors) (c : Sign) :
    (∑ r ∈ U₀, ‖subtotal r e u₀ a X P ⌊2*X⌋₊ I (sample F₀ 0 X) b Φ c (initial P)‖) ≤
      K^26*(2*X) * charge K W₀ d U₀ := by
  let F := (initial P).filter fun i => ¬ i*a = 1
  let G := fun r i => ∑ t ∈ partners (slice I e u₀) P i,
    amount r e u₀ a X ⌊2*X⌋₊ (sample F₀ 0 X) b Φ c i t
  let C := K^24*(2*X) * charge K W₀ d U₀
  have ht := charge_nn K W₀ d U₀
  have hx := ob.regime.Xpos
  have hk := ob.stage.control.pos
  have hc : 0 ≤ C := by unfold C; positivity
  have hp : Within F P := fun i hi => within_initial _ _ (mem_filter.mp hi).1
  have hh : Within F (2*X) := fun i hi => ⟨(hp i hi).1,(hp i hi).2.trans ob.upper⟩
  have hb (j : ℕ) : ∑ r ∈ U₀, ‖∑ i ∈ dyad F j, G r i‖ ≤ C := by
    rcases (dyad F j).eq_empty_or_nonempty with h₀|h₀
    · simpa only [h₀,sum_empty,norm_zero,sum_const_zero] using hc
    have hi := dyad_range hp j
    have hu' := hi.upper (dyad_within hp j) h₀
    have hs : Band (dyad F j) (2^j) a e := ⟨one_le_pow₀ (by norm_num),
      Nat.dvd_of_mem_divisors ha,fun i h => (hi i h).2,
      fun i h => (mem_filter.mp (mem_filter.mp h).1).2⟩
    exact ob.single_band rr he hu ha hs hu' c
  have hnon : ∑ r ∈ U₀, ‖∑ i ∈ F, G r i‖ ≤ (depth (2*X):ℝ)*C := by
    refine le_trans (b := ∑ _ ∈ Finset.range (depth (2*X)), C) ?_
      (by rw [sum_const,card_range,nsmul_eq_mul])
    exact row_triangle (fun r _ =>
      (sum_fiberwise_of_maps_to (fun i hi => depth_index hh hi) (G r)).symm) (fun j _ => hb j)
  have hv := depth_le ob.stage.control.scale (by linarith [ob.large] : 4 ≤ K) ob.stage.control.log
  have hc' : C + (depth (2*X):ℝ)*C ≤ K^26*(2*X) * charge K W₀ d U₀ := by
    rw [add_comm,← add_one_mul]
    exact (mul_le_mul_of_nonneg_right hv hc).trans_eq (by unfold C; ring)
  refine le_trans ?_ ((add_le_add (ob.principal rr he hu ha c) hnon).trans hc')
  rw [← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  change ‖∑ i ∈ initial P, G r i‖ ≤ _
  rw [← sum_filter_add_sum_filter_not (s := initial P) (fun i => i*a = 1)]
  exact norm_add_le _ _

theorem absolute_rows (he : e ∈ d.divisors) (c : Sign) :
    (∑ r ∈ U₀, ‖expandCells r e (shiftsBox (4*(X/r))) c (initial (2*X))
        (mangoldtWeight (sample F₀ 0 X)) (translate Φ 0 X) I b‖) ≤
      K^28*(2*X) * charge K W₀ d U₀ := by
  have he' := Nat.pos_of_mem_divisors he
  have : NeZero e := ⟨he'.ne'⟩
  have heu := ob.stage.control.small he' (ob.ele rr.pos rr.le he)
  have hl : ((locals e).card : ℝ) ≤ K :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans heu
  have hK := ob.stage.control.pos
  have hx := ob.regime.Xpos
  have ht := charge_nn K W₀ d U₀
  refine le_trans (b := ∑ _ ∈ locals e, ∑ _ ∈ e.divisors,
      K^26*(2*X) * charge K W₀ d U₀) ?_ ?_
  · refine row_triangle (fun r _ => expanded r _ c _ _ _ ob.support) fun u hu => ?_
    exact row_triangle (fun _ _ => rfl) (fun _ ha => ob.all_bands rr he hu ha c)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hl heu (by positivity) hK.le)
    (by positivity)).trans_eq (by ring)

end Setup

end Sift


end
end PrimeVariance
