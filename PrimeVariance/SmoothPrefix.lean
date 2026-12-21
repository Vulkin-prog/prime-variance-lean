module

public import PrimeVariance.PrimitivePrefix
public import PrimeVariance.PairedTests
public import PrimeVariance.Paired
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Partial summation for the smooth character sum -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Vaughan

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}

open Paired

theorem two_steps_of_deriv (h : ∀ x : ℝ, (1+|x|)^4 * ‖deriv W x‖ ≤ A) :
    TwoSteps W (16*A) := by
  constructor
  · exact step_of_decay fun x => by rw [← norm_deriv_eq_norm_fderiv]; exact h x
  · apply step_of_decay
    intro x
    rw [← norm_deriv_eq_norm_fderiv]
    change (1+|x|)^4 * ‖deriv (fun y => W (-y)) x‖ ≤ A
    rw [deriv_comp_neg,norm_neg]
    simpa only [abs_neg] using h (-x)

theorem conjugate_steps (h : TwoSteps W A) : TwoSteps (Smooth.conjugate W) A := by
  constructor
  · intro R H hr hl hu n
    simpa only [Paired.step,Paired.sample,Smooth.conjugate_apply,← map_sub,Complex.norm_conj]
      using h.pos hr hl hu n
  · intro R H hr hl hu n
    simpa only [Paired.step,Paired.sample,Smooth.reflect_apply,Smooth.conjugate_apply,← map_sub,Complex.norm_conj]
      using h.neg hr hl hu n

theorem primitive_prefix [NeZero q] (hp : χ.IsPrimitive) (hq : q ≠ 1) (j : ℕ) :
    ‖∑ n ∈ Icc 1 j, χ n‖ ≤ √q * (1+Real.log q) := by
  rw [show Icc 1 j = Ioc 0 j by ext; simp only [mem_Icc,mem_Ioc]; omega]
  exact norm_sum_le_of_isPrimitive hp hq j

theorem positive_bound {ω : ℕ → ℂ} (ha : 0 ≤ A) (hs : StepBound W A)
    (hH : 0 < H) (hu : ∀ n : ℕ, ‖ω n‖ ≤ 1) (hp : ∀ j, ‖∑ n ∈ Icc 1 j, ω n‖ ≤ B) :
    ‖positive W H ω‖ ≤ A*B := by
  have hb := (norm_nonneg _).trans (hp 0)
  apply le_of_tendsto (tendsto_abel W hH hu).norm
  refine Eventually.of_forall fun l => ?_
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range l, (A*weight H j)*B := by
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul]
      have h₁ := weight_pos hH j
      have h₂ := hs hH le_rfl (show H ≤ 2*H by linarith) j
      have h₃ := h₂.trans (div_le_self (by positivity) (one_le_pow₀ (ratio_ge hH j)))
      refine mul_le_mul h₃ ?_ (norm_nonneg _) (by positivity)
      simpa only [prefix_eq, poly,one_mul] using hp (j+1)
    _ ≤ A*B := by
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha (sum_weight_le hH l)) hb

theorem smooth_prefix [NeZero q] (hp : χ.IsPrimitive) (hq : q ≠ 1)
    (ha : 0 ≤ A) (hs : TwoSteps (Smooth.conjugate W) A) (hH : 0 < H) :
    ‖Ksum W H χ‖ ≤ 2*A*(√q * (1+Real.log q)) := by
  rw [short_eq,twisted_split_sign _ hH _ hq,two_mul,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact positive_bound ha hs.pos hH (fun _ => χ.norm_le_one _) (primitive_prefix hp hq)
  · rw [norm_mul,DirichletCharacter.norm_neg_one,one_mul]
    exact positive_bound ha hs.neg hH (fun _ => χ.norm_le_one _) (primitive_prefix hp hq)

end Vaughan


end
end PrimeVariance
