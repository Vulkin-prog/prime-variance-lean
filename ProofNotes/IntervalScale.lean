module

public import ProofNotes.IntervalBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The frequency cutoff for a short interval -/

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

structure WidthCost (F : Finset ι) (ω : ι → ℕ → ℂ) (D X Z H T K : ℝ) (l : ℕ)
    (V W₀ E : ℝ) : Prop extends HybridData F ω D X H T K l where
  capSize : Capacity (H^5) V W₀
  width : D ≤ V^2*E*(Z/X)
  extra : 1 ≤ E
  size : 1 ≤ Z

/-- At the cutoff L·u = 1 the two estimates on the coefficient agree. -/
theorem octave_loss (hu : 0 ≤ u) (hl : 0 < L) :
    min u (1/L)^4 * max 1 (L*u)^3 * L ≤ u^3 := by
  rcases le_total (L*u) 1 with hv|hv
  · have hs : u ≤ 1/L := (le_div_iff₀ hl).mpr (by rwa [mul_comm])
    rw [max_eq_left hv,min_eq_left hs,one_pow,mul_one]
    rw [show u^4*L = u^3*(L*u) by ring]
    exact mul_le_of_le_one_right (by positivity) hv
  · have hs : 1/L ≤ u := (div_le_iff₀ hl).mpr (by rwa [mul_comm])
    rw [max_eq_right hv,min_eq_right hs]
    exact le_of_eq (by field_simp)

/-- A convenient form for summing the norm estimates. -/
def allowance (H W₀ E u : ℝ) (F : Finset ι) (w : ι → ℝ) :=
  √(√((H^5)^4 * W₀ * (E*u)^3 * ∑ i ∈ F, w i ^ 4))
section
variable (h : WidthCost F ω D X Z H T K l V W₀ E)
include h

theorem WidthCost.zpos : 0 < Z := zero_lt_one.trans_le h.size

theorem WidthCost.wpos : 0 < W₀ := zero_lt_one.trans_le h.capSize.one

theorem WidthCost.epos : 0 < E := zero_lt_one.trans_le h.extra

theorem WidthCost.height_cost (hj : 0 < J) (hJ : J ≤ 2*(l+1)) :
    HeightCost F ω D H T K J V W₀ (E*max 1 (J*(Z/X))) := by
  have he := h.epos
  have hm : 1 ≤ max 1 (J*(Z/X)) := le_max_left _ _
  refine ⟨h.height hj hJ,h.capSize,?_,one_le_mul_of_one_le_of_one_le h.extra hm⟩
  calc
    _ ≤ J*(V^2*E*(Z/X)) := mul_le_mul_of_nonneg_left h.width (by positivity)
    _ = V^2*(E*(J*(Z/X))) := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

theorem WidthCost.allowance_pow (w : ι → ℝ) :
    allowance H W₀ E (Z/X) F w ^ 4 =
      (H^5)^4 * W₀ * (E*(Z/X))^3 * ∑ i ∈ F, w i ^ 4 := by
  have := h.wpos
  have := h.epos
  have := h.zpos
  have := h.pos
  have := fourth_nonneg w F
  exact sqrt4 _ (by positivity)

theorem WidthCost.allowance_error (w : ι → ℝ) (hw : ∀ i ∈ F, 0 ≤ w i) :
    ∑ i ∈ F, w i ≤ K * allowance H W₀ E (Z/X) F w := by
  have ht : ∑ _i ∈ F, ‖(1:ℂ)‖^2 ≤ (F.card:ℝ) := by simp
  have hs := three_tests (a:=fun _ => (1:ℂ)) (by simp) ht ht ht w hw
  simp only [total,norm_one,mul_one,← sq] at hs
  have hk := h.parts.budget.pos
  have hd := h.dpos
  have hz := h.zpos
  have hx := h.pos
  have he := h.epos
  have h₀ := h.capSize.height
  have hf := fourth_nonneg w F
  have h₁ : (F.card:ℝ)^3 ≤ K^4*((H^5)^4*W₀*(E*(Z/X))^3) := by
    calc
      _ ≤ (4*(V^2*E*(Z/X)))^3 := by
        exact pow_le_pow_left₀ (by positivity)
          (h.family.size.trans (mul_le_mul_of_nonneg_left h.width (by norm_num))) 3
      _ = 64 * (V^6 * (E*(Z/X))^3) := by ring
      _ ≤ K^4 * ((H^5)^4*W₀*(E*(Z/X))^3) := by
        have hb := zero_lt_one.trans_le h₀
        have : 64 ≤ K^4 :=
          (by norm_num : (64:ℝ) ≤ 4096^4).trans
            (pow_le_pow_left₀ (by norm_num) h.parts.budget.large 4)
        have hw' := h.wpos
        have hb' := h.capSize.flat.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ h₀ (by decide : 2 ≤ 4)) hw'.le)
        gcongr
  apply (pow_le_pow_iff_left₀ (sum_nonneg hw)
    (show 0 ≤ K * allowance H W₀ E (Z/X) F w from mul_nonneg hk.le (Real.sqrt_nonneg _)) (by decide : (4:ℕ) ≠ 0)).mp
  rw [mul_pow,h.allowance_pow,← mul_assoc (K^4)]
  exact hs.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h₁ hf))
end

end
end PrimeVariance.IntervalPair
