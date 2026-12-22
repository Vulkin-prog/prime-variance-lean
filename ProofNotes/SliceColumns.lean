module

public import ProofNotes.SliceResponse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Carry one common density bound through both summations by parts -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.DensityProof
@[expose] public section

open Mixed Exc Vaughan Sift
open scoped Moebius SchwartzMap FourierTransform
variable {X Q K S T A B D M R W₀ P P₀ L H z x y u v τ β η δ ε θ ν : ℝ}
variable {s I U : Finset ℕ} {a d e i j k l m n q r t₀ u₀ h₀ : ℕ}
variable {f b : ℕ → ℂ} {F₀ : ℝ → ℂ} {Φ : 𝓢(ℝ,ℂ)}
variable {C W α : ℝ} {U₀ : Finset ℕ} {N₀ : ℕ} {c : Sign}
variable {z₀ : ∀ i : ℕ, DC (i*a) → ℂ}
open Translate

variable (mv : Moving T K P S W₀ A R H s a e t₀ h₀ z₀)
variable (hw₀ : 0 ≤ W)
variable (splitter : ∀ {j : ℕ}, (j:ℝ) ≤ T → Split T S K W s a e j)
include mv hw₀ splitter

theorem fixed_column (hj : (j:ℝ) ≤ T) (hw : Column H C f) (hu : Within U₀ R) :
    ∑ r ∈ U₀, ‖sweep s z₀ H (e*t₀) h₀ j f r‖ ≤
      C * (K^6*T*e*√e/t₀ * price K W e U₀) := by
  have hc := hw.nn
  have hK := mv.control.pos
  have hS := zero_lt_one.trans_le mv.band.lower
  have ht := mv.tpos
  have hh := splitter hj
  let z := fun i χ => z₀ i χ * shortSum H (e*t₀) h₀ f χ
  have he (r : ℕ) : sweep s z₀ H (e*t₀) h₀ j f r =
      response s z (fun _ χ => twist (Icc 1 j) Λ χ) r := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun χ _ => ?_
    unfold z amp
    ring
  simp_rw [he]
  refine (prime_response (z₀ := z) hh mv.band mv.apos mv.epos hw₀
    mv.control.Xpos.le mv.large mv.R_one hu mv.compared (by positivity)
    (fun _ hi => mv.pointwise hw hi)).trans_eq ?_
  rw [Real.sqrt_mul hS.le]
  field_simp
  rw [Real.sq_sqrt hS.le]
  ring

theorem varying_column (hj : (j:ℝ) ≤ T) {g : ℝ → ℂ} (hw : Regular g C)
    (hu : Within U₀ R) (hα : |α| *R*H ≤ 8) :
    ∑ r ∈ U₀, ‖sweep s z₀ H (e*t₀) h₀ j (plane g α r) r‖ ≤
      80*C * (K^6*T*e*√e/t₀ * price K W e U₀) := by
  obtain ⟨b,hb,hc,he⟩ := hw.columns mv.H_one mv.R_one hα
  have hp := mv.control.Xpos
  have hx := price_nn K W e U₀
  let B := K^6*T*e*√e/t₀ * price K W e U₀
  have hh : 0 ≤ B := by unfold B; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hh)
  rw [sum_mul]
  have hr (r : ℕ) (h : r ∈ U₀) := (mem_initial
    (zero_le_one.trans mv.R_one) _).mpr (hu _ h)
  refine row_triangle (fun r h => sweep_edges (S := s) (z := z₀) (h := h₀) (j := j) (H := H)
    (hr r h) (plane g α) (e*t₀)) ?_
  intro i hi
  refine le_trans ?_ (fixed_column mv hw₀ splitter hj (he i hi) hu)
  refine sum_le_sum fun r _ => ?_
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

theorem smooth_packet (hΦ : SmoothSize Φ C) (c : Sign) (hx : 0 < X)
    (hf : Samples 0 N₀ f D) (hN : (N₀:ℝ) ≤ 2*X) (ht : 2*X = T)
    (hK : 4*D*C ≤ K) (hu : Within U₀ R) (hα : |α| *R*H ≤ 8) :
    ∑ r ∈ U₀, ‖packet s z₀ H (e*t₀) h₀ N₀ α (sectionAt c f Φ X) r‖ ≤
      K^8*T*e*√e/t₀ * price K W e U₀ := by
  have hk := mv.control.pos
  have hT := mv.control.Xpos
  have hp := price_nn K W e U₀
  obtain ⟨b,_,hc,he⟩ := hΦ.edges c hx hf hN
  let B := K^6*T*e*√e/t₀ * price K W e U₀
  have hB : 0 ≤ B := by unfold B; positivity
  have hb : ∑ i ∈ Icc 1 N₀, 80*b i ≤ K^2 := by
    rw [← mul_sum,sq]
    exact (mul_le_mul_of_nonneg_left (hc.trans hK) (by norm_num : (0:ℝ) ≤ 80)).trans
      (mul_le_mul_of_nonneg_right (by linarith [mv.large]) hk.le)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hb hB).trans_eq (by unfold B; ring))
  rw [sum_mul]
  exact row_triangle (fun _ _ => packet_edges _ _)
    (fun i hi => varying_column mv hw₀ splitter ((Nat.cast_le.mpr (mem_Icc.mp hi).2).trans
      (hN.trans_eq ht)) (he i hi) hu hα)
end
end PrimeVariance.DensityProof
