module

public import PrimeVariance.PairCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The four- and five-factor alternatives -/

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

namespace Capacity
variable (h : Capacity T V W₀)
include h

/-- Two largest single factors M,N and the product L of two smaller factors. -/
theorem four_groups (hm : 1 ≤ M) (hn : 1 ≤ N) (hl : 1 ≤ L) (hx : N ≤ M) (hu : M ≤ V)
    (hy : L ≤ M*N) (ht : M*N*L ≤ T) : Fits T V W₀ M N L := by
  by_cases hh : N*L ≤ V^2
  · exact Or.inl ⟨hu,hh⟩
  have hm' := zero_lt_one.trans_le hm
  have hn' := zero_lt_one.trans_le hn
  have hl' := zero_lt_one.trans_le hl
  have hv := zero_lt_one.trans_le h.pos
  have hT := zero_lt_one.trans_le h.height
  have hw := zero_lt_one.trans_le h.one
  have h₁ : M*N ≤ V^2 := by rw [sq]; have := hx.trans hu; gcongr
  have h₂ : V^2 ≤ N*L := le_of_not_ge hh
  have h₃ : V^2 ≤ M*L := h₂.trans (by gcongr)
  have h₄ : L ≤ √T := (Real.le_sqrt hl'.le hT.le).mpr
    ((by rw [sq]; gcongr : L^2 ≤ M*N*L).trans ht)
  right
  rw [max_eq_left h₁,max_eq_right h₂,max_eq_right h₃]
  calc
    _ = V^2*(M*N*L)*L := by ring
    _ ≤ √T*W₀*T*√T := by have := h.four; gcongr
    _ = T^2*W₀ := by
      rw [show √T*W₀*T*√T = (√T)^2*T*W₀ by ring,Real.sq_sqrt hT.le]
      ring

/-- M and N are the two disjoint pairs, L is the largest single factor. -/
theorem five_groups (h₁ : V ≤ M) (h₂ : V ≤ N) (hl : 1 ≤ L)
    (hu : M*N ≤ L^4) (ht : M*N*L ≤ T) : Fits T V W₀ M N L := by
  have hv := zero_lt_one.trans_le h.pos
  have hm := hv.trans_le h₁
  have hn := hv.trans_le h₂
  have hl' := zero_lt_one.trans_le hl
  have hT := zero_lt_one.trans_le h.height
  have hp : M*N ≤ T^((4:ℝ)/5) := by
    apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ M*N)
      (by positivity : 0 ≤ T^((4:ℝ)/5)) (by decide : (5:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast hT.le,
      show (4:ℝ)/5*(5:ℕ) = (4:ℕ) by norm_num,Real.rpow_natCast]
    calc
      _ = (M*N)^4 * (M*N) := by ring
      _ ≤ (M*N)^4 * L^4 := by gcongr
      _ = (M*N*L)^4 := (mul_pow _ _ _).symm
      _ ≤ T^4 := by gcongr
  have hx : M*L ≤ V^2 := by
    apply (mul_le_mul_iff_left₀ hv).mp
    rw [← pow_succ]
    exact (by rw [mul_right_comm]; gcongr : M*L*V ≤ M*N*L).trans (ht.trans h.cube)
  have hy : N*L ≤ V^2 := by
    apply (mul_le_mul_iff_left₀ hv).mp
    rw [← pow_succ]
    exact (by rw [mul_comm (N*L),← mul_assoc]; gcongr : N*L*V ≤ M*N*L).trans
      (ht.trans h.cube)
  right
  rw [max_eq_right (by rw [sq]; gcongr : V^2 ≤ M*N),max_eq_left hx,max_eq_left hy]
  exact (le_trans (le_of_eq (by ring : M*N*V^2*V^2 = V^4*(M*N)))
    (mul_le_mul_of_nonneg_left hp (by positivity))).trans h.five

theorem six_groups (h₁ : V < M) (h₂ : V < N) (h₃ : V < L)
    (ht : M*N*L ≤ T) : False := by
  have hv := zero_lt_one.trans_le h.pos
  have hm := hv.trans h₁
  have hn := hv.trans h₂
  have hl := hv.trans h₃
  have he : V^3 < M*N*L := by rw [pow_succ,sq]; gcongr
  exact not_lt.mpr (ht.trans h.cube) he
end Capacity

end Sift


end
end PrimeVariance
