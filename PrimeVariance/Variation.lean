module

public import PrimeVariance.FiniteMixed
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite variation bounds for a moving test function -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

variable {o p : ℕ} {N : Finset ℕ} {T : Finset ℤ} {F : ℕ → ℤ → ℂ}
  {D V H U : ℝ} {g : ℕ → ℝ}

/-- The last summand is an endpoint, so only changes strictly inside the
interval need to be estimated. This preserves the given values at jumps. -/
theorem layers_of_diff (hD : 0 ≤ D) (hV : 0 ≤ V)
    (hlast : ∀ n ∈ Ioc o p, ∀ k ∈ T, ‖F n k‖ ≤ D)
    (hg : ∀ i ∈ Ico (o+1) p, 0 ≤ g i)
    (hd : ∀ i ∈ Ico (o+1) p, ∀ k ∈ T, ‖F (i+1) k - F i k‖ ≤ g i)
    (hs : (∑ i ∈ Ico (o+1) p, g i) + D ≤ V) :
    Layers (Ioc o p) T F V := by
  let z (i : ℕ) (k : ℤ) := if i = p then F i k else F i k - F (i+1) k
  let C (i : ℕ) := if i = p then D else g i
  have hm (i : ℕ) (hi : i ∈ Ioc o p) (h : i ≠ p) : i ∈ Ico (o+1) p := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact mem_Ico.mpr ⟨hl,hu.lt_of_ne h⟩
  refine ⟨z,C,?_,?_,?_,?_⟩
  · intro j hj
    unfold C
    split
    · exact hD
    · exact hg _ (hm j hj ‹_›)
  · by_cases h : o+1 ≤ p
    · have he : Ioc o p = Ico (o+1) (p+1) := by ext; simp
      rw [he,sum_Ico_succ_top h]
      convert hs using 2
      · exact sum_congr rfl fun i hi => ite_eq_right (mem_Ico.mp hi).2.ne
      · exact ite_eq_left rfl
    · rw [Ioc_eq_empty_of_le (by omega : p ≤ o),sum_empty]
      exact hV
  · intro j hj k hk
    by_cases h : j = p
    · simpa only [C,z,ite_eq_left h] using hlast j hj k hk
    · simp only [C,z,ite_eq_right h,norm_sub_rev (F j k)]
      exact hd _ (hm j hj h) k hk
  · intro n hn k hk
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hn
    have he : (Ioc o p).filter (fun j => n ≤ j) = Ico n (p+1) := by ext; simp; omega
    rw [he,sum_Ico_succ_top h₂]
    have hi : ∑ j ∈ Ico n p, z j k = -∑ j ∈ Ico n p, (F (j+1) k - F j k) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j hj => by simp [z,(mem_Ico.mp hj).2.ne]
    rw [hi, sum_Ico_sub (fun i => F i k) h₂]
    simp [z]

variable {f : ℝ → ℂ} {s : Set ℝ} {y : ℕ → ℝ}

/-- Variation on an arbitrary increasing grid. -/
theorem sum_variation (hf : BoundedVariationOn f s) (hy : Monotone y)
    (hm : ∀ i ∈ Set.Icc o p, y i ∈ s) :
    ∑ i ∈ Ico o p, ‖f (y (i+1)) - f (y i)‖ ≤ (eVariationOn f s).toReal := by
  have h := ENNReal.toReal_mono hf (eVariationOn.sum_le_of_monotoneOn_Icc
    (f := f) (hy.monotoneOn _) hm)
  rw [ENNReal.toReal_sum (fun _ _ => edist_ne_top _ _)] at h
  simpa only [← dist_edist, dist_eq_norm] using h

/-- Boundedness with an explicit reference value. -/
theorem variation_norm (hf : BoundedVariationOn f s) {x z : ℝ} (hx : x ∈ s) (hz : z ∈ s) :
    ‖f x‖ ≤ ‖f z‖ + (eVariationOn f s).toReal := by
  exact (norm_le_norm_add_norm_sub' _ _).trans
    (add_le_add_right ((dist_eq_norm _ _).symm.le.trans (hf.dist_le hx hz)) _)


/-- A sampled weight with an envelope and an internal variation bound. -/
structure Samples (o p : ℕ) (g : ℕ → ℂ) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  sup : ∀ i ∈ Ioc o p, ‖g i‖ ≤ D
  variation : ∑ i ∈ Ico (o+1) p, ‖g (i+1) - g i‖ ≤ D

variable {a : ℕ → ℂ} {W : ℤ → ℂ} {K Z : ℝ}

theorem Samples.layers (h : Samples o p a D) (hH : 0 ≤ H) (hZ : 0 < Z)
    (hlen : ((Ioc o p).card : ℝ) ≤ 3 * Z)
    (hW : ∀ m, ‖W m‖ ≤ H) (hs : ∀ m n : ℤ, |m-n| = 1 → ‖W m - W n‖ ≤ H / Z)
    (hk : 5*D*H ≤ K) (c : Sign) (r : ℕ) (T : Finset ℤ) :
    Layers (Ioc o p) T (joint c r a W) K := by
  have hD := h.nonneg
  have hK : 0 ≤ K := (by positivity : 0 ≤ 5*D*H).trans hk
  let G (i : ℕ) := ‖a (i+1) - a i‖ * H + D * (H/Z)
  have he (i : ℕ) (hi : i ∈ Ico (o+1) p) : i ∈ Ioc o p :=
    mem_Ioc.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.le⟩
  apply layers_of_diff (g := G) (mul_nonneg hD hH) hK
  · intro n hn k _
    rw [joint,norm_mul]
    exact mul_le_mul (h.sup n hn) (hW _) (norm_nonneg _) hD
  · intro i _
    unfold G
    positivity
  · intro i hi k _
    let m := orient c (i+1) + k*r
    let n := orient c i + k*r
    have hh : |m-n| = 1 := by cases c <;> simp [m,n,orient]
    change ‖a (i+1) * W m - a i * W n‖ ≤ _
    rw [show a (i+1) * W m - a i * W n =
      (a (i+1) - a i)*W m + a i * (W m - W n) by ring]
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hW _) (norm_nonneg _))
      (mul_le_mul (h.sup _ (he _ hi)) (hs _ _ hh) (norm_nonneg _) hD)
  · have hc : ((Ico (o+1) p).card : ℝ) ≤ 3 * Z :=
      (Nat.cast_le.mpr (card_le_card (show Ico (o+1) p ⊆ Ioc o p from fun {_} hi => he _ hi))).trans hlen
    unfold G
    rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul]
    apply le_trans _ hk
    refine (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right h.variation hH)
      (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ D * (H/Z)))) _).trans_eq ?_
    field_simp
    ring

theorem samples_of_grid (hf : BoundedVariationOn f s) (hy : Monotone y)
    (hm : ∀ i ∈ Ioc o p, y i ∈ s) {z : ℝ} (hz : z ∈ s) :
    Samples o p (fun n => f (y n)) (‖f z‖ + (eVariationOn f s).toReal) := by
  refine ⟨by positivity, fun i hi => variation_norm hf (hm _ hi) hz, ?_⟩
  exact (sum_variation hf hy (fun i hi => hm i (mem_Ioc.mpr hi))).trans
    (le_add_of_nonneg_left (norm_nonneg _))
end Mixed

end
end PrimeVariance
