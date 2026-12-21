module

public import PrimeVariance.ColumnBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the modulus-dependent smooth weight in the adjoint estimate -/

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

theorem row_triangle {z : ι → ℕ → ℂ} {f : ℕ → ℂ}
    (he : ∀ r ∈ U₀, f r = ∑ i ∈ F, z i r)
    (h : ∀ i ∈ F, ∑ r ∈ U₀, ‖z i r‖ ≤ w i) :
    ∑ r ∈ U₀, ‖f r‖ ≤ ∑ i ∈ F, w i := by
  refine le_trans ?_ (sum_le_sum h)
  rw [sum_comm]
  exact sum_le_sum fun r hr => (congrArg norm (he r hr)).le.trans (norm_sum_le _ _)

namespace Moving
variable (mv : Moving T K P S W₀ A R H s a e t₀ h₀ z₀)
include mv

theorem fixed_column (hj : (j:ℝ) ≤ T) (hw : Column H C f) (hu : Within U₀ R) :
    ∑ r ∈ U₀, ‖sweep s z₀ H (e*t₀) h₀ j f r‖ ≤
      C * (K^6*T*e*√e/t₀ * penalty K W₀ U₀) := by
  have : NeZero a := ⟨mv.apos.ne'⟩
  have : NeZero e := ⟨mv.epos.ne'⟩
  have hc := hw.nn
  have hK := mv.control.pos
  have hS := zero_lt_one.trans_le mv.band.lower
  have ht := mv.tpos
  have hh := mv.size.split mv.band mv.scale mv.ele hj
  let z := fun i χ => z₀ i χ * shortSum H (e*t₀) h₀ f χ
  have he (r : ℕ) : sweep s z₀ H (e*t₀) h₀ j f r =
      response s z (fun _ χ => twist (Icc 1 j) Λ χ) r := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun χ _ => ?_
    unfold z amp
    ring
  simp_rw [he]
  refine (response_prime (z₀ := z) hh mv.band mv.apos mv.epos (zero_le_one.trans mv.size.one)
    mv.control.Xpos.le mv.large mv.R_one hu mv.compared (by positivity)
    (fun _ hi => mv.pointwise hw hi)).trans_eq ?_
  rw [Real.sqrt_mul hS.le]
  field_simp
  rw [Real.sq_sqrt hS.le]
  ring

theorem varying_column (hj : (j:ℝ) ≤ T) {g : ℝ → ℂ} (hw : Regular g C)
    (hu : Within U₀ R) (hα : |α| *R*H ≤ 8) :
    ∑ r ∈ U₀, ‖sweep s z₀ H (e*t₀) h₀ j (plane g α r) r‖ ≤
      80*C * (K^6*T*e*√e/t₀ * penalty K W₀ U₀) := by
  obtain ⟨b,hb,hc,he⟩ := hw.columns mv.H_one mv.R_one hα
  have hp := mv.control.Xpos
  have hx := penalty_nonneg K W₀ U₀
  let B := K^6*T*e*√e/t₀ * penalty K W₀ U₀
  have hh : 0 ≤ B := by unfold B; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hh)
  rw [sum_mul]
  have hr (r : ℕ) (h : r ∈ U₀) := (mem_initial
    (zero_le_one.trans mv.R_one) _).mpr (hu _ h)
  refine row_triangle (fun r h => sweep_edges (S := s) (z := z₀) (h := h₀) (j := j) (H := H)
    (hr r h) (plane g α) (e*t₀)) ?_
  intro i hi
  refine le_trans ?_ (mv.fixed_column hj (he i hi) hu)
  refine sum_le_sum fun r _ => ?_
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

theorem smooth_packet (hΦ : SmoothSize Φ C) (c : Sign) (hx : 0 < X)
    (hf : Samples 0 N₀ f D) (hN : (N₀:ℝ) ≤ 2*X) (ht : 2*X = T)
    (hK : 4*D*C ≤ K) (hu : Within U₀ R) (hα : |α| *R*H ≤ 8) :
    ∑ r ∈ U₀, ‖packet s z₀ H (e*t₀) h₀ N₀ α (sectionAt c f Φ X) r‖ ≤
      K^8*T*e*√e/t₀ * penalty K W₀ U₀ := by
  have hk := mv.control.pos
  have hT := mv.control.Xpos
  have hp := penalty_nonneg K W₀ U₀
  obtain ⟨b,_,hc,he⟩ := hΦ.edges c hx hf hN
  let B := K^6*T*e*√e/t₀ * penalty K W₀ U₀
  have hB : 0 ≤ B := by unfold B; positivity
  have hb : ∑ i ∈ Icc 1 N₀, 80*b i ≤ K^2 := by
    rw [← mul_sum,sq]
    exact (mul_le_mul_of_nonneg_left (hc.trans hK) (by norm_num : (0:ℝ) ≤ 80)).trans
      (mul_le_mul_of_nonneg_right (by linarith [mv.large]) hk.le)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hb hB).trans_eq (by unfold B; ring))
  rw [sum_mul]
  exact row_triangle (fun _ _ => packet_edges _ _)
    (fun i hi => mv.varying_column ((Nat.cast_le.mpr (mem_Icc.mp hi).2).trans
      (hN.trans_eq ht)) (he i hi) hu hα)

end Moving

end Sift


end
end PrimeVariance
