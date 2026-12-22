module

public import ProofNotes.IntervalOctave
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted estimates for sharp integer prefixes of short intervals -/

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

/-- Attaching the real weights to each row keeps the full
Heath-Brown expansion linear without changing the product families. -/
def weightedRows (w : ι → ℝ) (ω : ι → ℕ → ℂ) (i : ι) (n : ℕ) := (w i:ℂ)*ω i n

theorem weighted_eq (hw : ∀ i ∈ F, 0 ≤ w i) (s : Finset ℕ) (A : ArithmeticFunction ℝ) :
    firstSum s F (weightedRows w ω) A = total F w (fun r => restricted s (ω r) A) := by
  refine sum_congr rfl fun r hr => ?_
  have he : restricted s (weightedRows w ω r) A = (w r:ℂ)*restricted s (ω r) A := by
    simp only [restricted_eq,weightedRows,mul_sum,mul_left_comm]
  rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw r hr)]
section
variable (h : WidthCost F ω D X Z H T K l V W₀ E)
include h

theorem WidthCost.weighted_box (hs : Prefix X Z p) (hg : ProductBox G₁ H T K)
    (hw : ∀ i ∈ F, 0 ≤ w i) :
    firstSum (Ioc ⌊X⌋₊ p) F (weightedRows w ω) (Sift.product G₁) ≤
      K^77 * allowance H W₀ E (Z/X) F w := by
  have hb := h.parts.budget
  have hk := hb.pos
  have ha : 0 ≤ allowance H W₀ E (Z/X) F w := Real.sqrt_nonneg _
  rcases le_or_gt (2^30*volume G₁) X with hu|hu
  · have hz (i : ℕ) (hi : i ∈ Ioc ⌊X⌋₊ p) : Sift.product G₁ i = 0 := by
      have hl := (Nat.floor_lt h.pos.le).mp (mem_Ioc.mp hi).1
      exact (hg.bundle_ok h.parts.range hb).above i (lt_of_le_of_lt
        ((mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hg.degree_le) hg.pos.le).trans hu) hl)
    rw [first_zero hz]
    positivity
  rw [weighted_eq hw]
  calc
    _ ≤ total F w (restrictedApprox X T p l (Sift.product G₁) ω) +
        K^40 * ∑ i ∈ F, w i := by
      unfold total
      rw [mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      rw [mul_comm (K^40),← mul_add]
      exact mul_le_mul_of_nonneg_left ((norm_le_norm_add_norm_sub' _ _).trans
        (add_le_add_right ((norm_sub_rev _ _).le.trans (h.row_error hg hu hs i)) _)) (hw i hi)
    _ ≤ K^76*allowance H W₀ E (Z/X) F w + K^40*(K*allowance H W₀ E (Z/X) F w) :=
      add_le_add (h.weighted_approx hs hg hw)
        (mul_le_mul_of_nonneg_left (h.allowance_error w hw) (by positivity))
    _ ≤ 2*(K^76*allowance H W₀ E (Z/X) F w) := by
      rw [← mul_assoc (K^40),← pow_succ,two_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb.one (by decide)) ha)
    _ ≤ _ := hb.inflate_mul (by norm_num) (by decide) ha

theorem WidthCost.weighted_prime (hs : Prefix X Z p) (hw : ∀ i ∈ F, 0 ≤ w i) :
    total F w (fun r => restricted (Ioc ⌊X⌋₊ p) (ω r) Λ) ≤
      K^108 * allowance H W₀ E (Z/X) F w := by
  have hk := h.parts.budget.pos
  have ha : 0 ≤ allowance H W₀ E (Z/X) F w := Real.sqrt_nonneg _
  have hu : Within (Ioc ⌊X⌋₊ p) (H^5) := by rw [h.root]; exact prefix_within hs
  rw [← weighted_eq hw]
  exact (expand_vonMangoldt h.parts hu (by positivity) (fun _ hg =>
    h.weighted_box hs hg hw)).trans_eq (by ring)

/-- Fourth dual bound for the von Mangoldt polynomial with integer endpoints.
The factor (Z/X)^3 comes from the full sum over heights. -/
theorem WidthCost.sharp_prime (hs : Prefix X Z p) :
    FourthDual F (fun r => restricted (Ioc ⌊X⌋₊ p) (ω r) Λ)
      (K^432*(2*X)^4 * W₀ * (E*(Z/X))^3) := by
  intro w hw
  refine (pow_le_pow_left₀ (total_nonneg hw _) (h.weighted_prime hs hw) 4).trans_eq ?_
  rw [mul_pow,h.allowance_pow,h.root]
  ring
end

end
end PrimeVariance.IntervalPair
