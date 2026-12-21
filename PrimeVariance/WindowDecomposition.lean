module

public import PrimeVariance.WindowAtoms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dyadic expansions for one, the logarithm and the truncated Möbius function -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Height

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι κ : Type*} {F : Finset ι} {G : Finset κ} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G₀ V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o J b₁ b₂ l₁ l₂ r₁ r₂ : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {Λ₀ : ℕ → ℝ}
variable {W Φ : 𝓢(ℝ, ℂ)} {φ ψ : ℝ → ℂ}
variable {A₀ B₀ C₀ D₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ} {v₁ τ ρ ν ℓ₀ α : ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {t₀ i₀ j₀ : ℤ}

open Vaughan
open Sift (Factor degree volume product bundle product_cons volume_cons degree_cons volume_one bundle_valid)

variable {p₁ p₂ p₃ p₄ : Factor} {G₁ G₂ G₃ G₄ L₀ L₁ L₂ : List Factor}

variable {γ : ℝ → ℝ} {β₀ : ℝ}

def logFactor (i : ℕ) (b : Bool) :=
  if b then smoothFactor logSlice (2^i) 1
  else smoothFactor sliceWeight (2^i) (Real.log (2^i))

theorem log_pair (i : ℕ) (hn : 0 < n) :
    ∑ b : Bool, (logFactor i b).fn n = sliceWeight (n/2^i) * Real.log n := by
  simp only [Fintype.sum_bool,logFactor,Bool.false_eq_true,ite_true,ite_false,weighted_apply _ _ _ hn,
    logSlice,Real.log_div (by positivity : (n:ℝ) ≠ 0) (by positivity : (2:ℝ)^i ≠ 0)]
  ring

namespace PartitionBounds
variable (h : PartitionBounds H T K)
include h

theorem ones_expansion : Expansion ones H T K := by
  refine ⟨ℕ,Finset.range (depth (H^5)+1),fun i => smoothFactor sliceWeight (2^i) 1,?_,?_,?_⟩
  · rw [card_range,Nat.cast_add,Nat.cast_one]
    exact (h.depth_upper h.range.within).trans (pow_le_pow_right₀ h.budget.one (by decide))
  · exact fun _ hi => smooth_piece slice_narrow h.base (h.scale hi).1
      (by simpa using h.budget.one : |(1:ℝ)| ≤ K)
  · intro n hn hu
    simp only [weighted_apply _ _ _ hn,one_mul,one_real hn]
    exact slice_sum (by have := h.range.pos; positivity) hn hu

theorem log_expansion : Expansion ArithmeticFunction.log H T K := by
  let s := Finset.range (depth (H^5)+1)
  have hk := h.budget.pos
  refine ⟨ℕ × Bool,s ×ˢ univ,fun p => logFactor p.1 p.2,?_,?_,?_⟩
  · have hh := h.depth_upper h.range.within
    simp only [s,card_product,card_range,card_univ,Fintype.card_bool,Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    rw [pow_succ K 2]
    exact mul_le_mul hh h.budget.control.two (by norm_num) (sq_nonneg _)
  · rintro ⟨i,b⟩ hi
    obtain ⟨hl,hu⟩ := h.scale (mem_product.mp hi).1
    cases b
    · have he : |Real.log (2^i)| ≤ K := by
        rw [abs_of_nonneg (Real.log_nonneg hl)]
        exact (Real.log_le_log (by positivity) (hu.trans
          (le_self_pow₀ h.range.oneT (by decide : 16 ≠ 0)))).trans h.budget.control.log
      exact smooth_piece slice_narrow h.base hl he
    · exact smooth_piece log_narrow h.logs hl (by simpa using h.budget.one : |(1:ℝ)| ≤ K)
  · intro n hn hu
    rw [sum_product,log_apply]
    simp_rw [log_pair _ hn]
    rw [← sum_mul]
    unfold s
    rw [slice_sum (by have := h.range.pos; positivity) hn hu,one_mul]

theorem mobius_expansion : Expansion (low H muReal) H T K := by
  let A := low H muReal
  have hh := h.range.one
  have hp := h.range.pos
  have ht := (le_self_pow₀ hh (by decide : 5 ≠ 0)).trans h.range.within
  refine ⟨ℕ,Finset.range (depth H),Sift.dyadic H A,?_,?_,?_⟩
  · rw [card_range]
    exact (le_add_of_nonneg_right zero_le_one).trans ((h.depth_upper ht).trans
      (pow_le_pow_right₀ h.budget.one (by decide)))
  · intro i hi
    have hc : Sift.Elementary A T K H :=
      ⟨fun n _ _ => (low_mu H n).trans h.budget.one,Or.inl (low_short _ _)⟩
    have he : (2:ℝ)^i ≤ H := by
      have hh' := two_depth hh
      have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (mem_range.mp hi)
      rw [pow_succ] at hu
      linarith
    have hv : Sift.Elementary A H K H :=
      ⟨fun n _ _ => (low_mu H n).trans h.budget.one,Or.inl (low_short _ _)⟩
    have hg := (hv.piece h.budget.one i).toValid
    refine ⟨⟨hg.one,hg.below,hg.above,?_⟩,by change 1 ≤ 2; decide,fun h => False.elim (he.not_gt h)⟩
    intro n hn hnT
    change |Sift.part H A i n| ≤ K^1
    rw [Sift.part_apply,pow_one]
    split
    · exact hc.1 n hn hnT
    · rw [abs_zero]; exact h.budget.pos.le
  · intro n hn _
    change (∑ i ∈ Finset.range (depth H), Sift.part H A i n) = A n
    by_cases hn' : (n:ℝ) ≤ H
    · exact Sift.part_sum hp.le A hn hn'
    have hz : A n = 0 := low_short muReal H n (not_le.mp hn')
    simp [Sift.part_apply,hz]

end PartitionBounds

end Height


end
end PrimeVariance
