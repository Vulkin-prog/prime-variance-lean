module

public import ProofNotes.IntervalScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sum within one octave before using the dual weights -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.IntervalPair
@[expose] public section

open Mixed Vaughan Sift Height
open scoped Moebius SchwartzMap FourierTransform
variable {ι κ : Type*} {F : Finset ι} {G₀ : Finset κ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V W₀ E Δ z x y u v δ ε θ ν : ℝ}
variable {q a d e i j k l m n p r t₀ u₀ h₀ J : ℕ} {s I : Finset ℕ}
variable {f b : ℕ → ℂ} {F₀ : ℝ → ℂ} {Φ W : 𝓢(ℝ,ℂ)} {c σ : Sign}
variable {ω : ι → ℕ → ℂ} {w : ι → ℝ} {a₁ a₂ a₃ : ι → ℂ}
variable {G₁ G₂ G₃ : List Factor} {p₁ p₂ p₃ : Factor}
variable {A₀ B₀ C₀ : ArithmeticFunction ℝ}

section
variable (h : WidthCost F ω D X Z H T K l V W₀ E)
include h

theorem WidthCost.scale_cost (hj : 0 < J) (w : ι → ℝ) :
    (8*min (Z/X) (1/(J:ℝ)))^4 *
      (K^291*(H^5)^4*W₀*(E*max 1 (J*(Z/X)))^3 * (3*(J:ℝ) * ∑ i ∈ F, w i ^ 4)) ≤
        (K^74 * allowance H W₀ E (Z/X) F w)^4 := by
  have hf := fourth_nonneg w F
  have hw := h.wpos
  have he := h.epos
  have hk := h.parts.budget.pos
  have hu := div_pos h.zpos h.pos
  have ha := octave_loss hu.le (Nat.cast_pos.mpr hj)
  have hc : 12288 ≤ K^5 := (by norm_num : (12288:ℝ) ≤ 4096^5).trans
    (pow_le_pow_left₀ (by norm_num) h.parts.budget.large 5)
  rw [mul_pow (K^74),h.allowance_pow]
  calc
    _ = 12288 * (min (Z/X) (1/(J:ℝ))^4 * max 1 (J*(Z/X))^3 * J) *
      (K^291*(H^5)^4*W₀*E^3 * ∑ i ∈ F, w i ^ 4) := by ring
    _ ≤ K^5 * (Z/X)^3 * (K^291*(H^5)^4*W₀*E^3 * ∑ i ∈ F, w i ^ 4) := by gcongr
    _ = _ := by ring

theorem WidthCost.whole (hj : 0 < J) (hJ : J ≤ 2*(l+1)) (hg : ProductBox G₁ H T K)
    (hw : ∀ i ∈ F, 0 ≤ w i) :
    8*min (Z/X) (1/(J:ℝ)) *
      ∑ t ∈ heights J, total F w (fun r => atPoly T ω G₁ (t,r)) ≤
        K^74 * allowance H W₀ E (Z/X) F w := by
  let w' (r : ℤ × ι) := w r.2
  have hw' : ∀ r ∈ heights J ×ˢ F, 0 ≤ w' r := fun r hr => hw r.2 (mem_product.mp hr).2
  have he := (h.height_cost hj hJ).weighted hg w' hw'
  have hf := fourth_nonneg w F
  have hz := h.zpos
  have hx := h.pos
  have hp := h.epos
  have hw₀ := h.wpos
  have hk := h.parts.budget.pos
  have hu : 0 ≤ 8*min (Z/X) (1/(J:ℝ)) := by positivity
  have hv := total_nonneg hw' (atPoly T ω G₁)
  simp only [total,sum_product,w',sum_const,nsmul_eq_mul] at he hv
  apply (pow_le_pow_iff_left₀ (mul_nonneg hu hv)
    (show 0 ≤ K^74 * allowance H W₀ E (Z/X) F w by unfold allowance; positivity)
    (by decide : (4:ℕ) ≠ 0)).mp
  rw [mul_pow]
  refine le_trans ?_ (h.scale_cost hj w)
  refine mul_le_mul_of_nonneg_left (he.trans ?_) (by positivity)
  have := heights_card hj
  gcongr

theorem WidthCost.each_octave (hs : Prefix X Z p) (hg : ProductBox G₁ H T K)
    (hw : ∀ i ∈ F, 0 ≤ w i) (i : ℕ) :
    (∑ t ∈ heights l with octave t = i, ‖prefixCoeff X p l t‖ *
      total F w (fun r => atPoly T ω G₁ (t,r))) ≤
        K^74 * allowance H W₀ E (Z/X) F w := by
  let s := (heights l).filter (fun t => octave t = i)
  by_cases hn : s.Nonempty
  · obtain ⟨t,ht⟩ := hn
    obtain ⟨ht',he⟩ := mem_filter.mp ht
    have hu : cap i ≤ 2*(l+1) := he ▸ octave_upper ht'
    have hv : s ⊆ heights (cap i) := by
      intro t ht
      rw [← (mem_filter.mp ht).2]
      exact octave_mem t
    let v := 8*min (Z/X) (1/(cap i:ℝ))
    have hj := cap_pos i
    have hx := h.pos
    have hz := h.zpos
    have hv' : 0 ≤ v := by unfold v; positivity
    calc
      _ ≤ ∑ t ∈ s, v * total F w (fun r => atPoly T ω G₁ (t,r)) := by
        exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_right
          (octave_estimate hs h.lower' (mem_filter.mp ht).1 (mem_filter.mp ht).2)
          (total_nonneg hw _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hv
          (fun _ _ _ => total_nonneg hw _)) hv').trans (h.whole hj hu hg hw)
  · rw [show (heights l).filter (fun t => octave t = i) = ∅ from not_nonempty_iff_eq_empty.mp hn,
      sum_empty]
    unfold allowance
    positivity

theorem WidthCost.weighted_approx (hs : Prefix X Z p) (hg : ProductBox G₁ H T K)
    (hw : ∀ i ∈ F, 0 ≤ w i) :
    total F w (restrictedApprox X T p l (Sift.product G₁) ω) ≤
      K^76 * allowance H W₀ E (Z/X) F w := by
  let a (t : ℤ) := ‖prefixCoeff X p l t‖ *
    total F w (fun r => atPoly T ω G₁ (t,r))
  have hk := h.parts.budget.pos
  have ha : 0 ≤ allowance H W₀ E (Z/X) F w := Real.sqrt_nonneg _
  calc
    _ ≤ ∑ t ∈ heights l, a t := by
      refine (total_triangle hw (heights l) (fun t r => prefixCoeff X p l t *
        atPoly T ω G₁ (t,r))).trans_eq ?_
      refine sum_congr rfl fun t _ => ?_
      simp only [a,total,mul_sum,norm_mul,mul_left_comm]
    _ = ∑ j ∈ range (depth (T^16)), ∑ t ∈ heights l with octave t = j, a t :=
      (sum_fiberwise_of_maps_to (fun _ ht => h.index_lt ht) a).symm
    _ ≤ ∑ _j ∈ range (depth (T^16)), K^74 * allowance H W₀ E (Z/X) F w :=
      sum_le_sum fun j _ => h.each_octave hs hg hw j
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right h.parts.budget.depth_card (by positivity)).trans_eq (by ring)
end

end
end PrimeVariance.IntervalPair
