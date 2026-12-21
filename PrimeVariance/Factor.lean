module

public import PrimeVariance.FiveFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Support and coefficient bounds under Dirichlet convolution -/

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

structure Factor where
  fn : ArithmeticFunction ℝ
  scale : ℝ
  degree : ℕ

namespace Factor

def unit : Factor := ⟨1,1,0⟩
def join (p r : Factor) : Factor :=
  ⟨p.fn*r.fn,p.scale*r.scale,p.degree+r.degree+1⟩

structure Valid (p : Factor) (T K : ℝ) : Prop where
  one : 1 ≤ p.scale
  below : ∀ n : ℕ, (n:ℝ) < p.scale → p.fn n = 0
  above : Short p.fn (2^p.degree*p.scale)
  bound : Extend p.fn T (K^p.degree)

theorem unit_valid (T K : ℝ) : unit.Valid T K := by
  refine ⟨le_rfl,?_,?_,?_⟩
  · intro n hn
    have hu : n < 1 := by exact_mod_cast (show (n:ℝ) < 1 from hn)
    simp [unit,hu.ne]
  · intro n hn
    have hn' : 1 < (n:ℝ) := by simpa [unit] using hn
    have hu : 1 < n := by exact_mod_cast hn'
    simp [unit,hu.ne']
  · intro n _ _
    simp only [unit,ArithmeticFunction.one_apply,pow_zero]
    split <;> norm_num

variable {p₁ p₂ : Factor}

theorem Valid.packed (h : p₁.Valid T K) (hk : 1 ≤ K) (hu : p₁.scale ≤ T)
    (hd : p₁.degree ≤ 12) : Packed p₁.fn T K p₁.scale := by
  have he : (2:ℝ)^p₁.degree ≤ 4096 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd).trans (by norm_num)
  exact ⟨h.one,hu,h.above.mono (mul_le_mul_of_nonneg_right he (zero_le_one.trans h.one)),
    fun n hn hi => (h.bound n hn hi).trans (pow_le_pow_right₀ hk hd)⟩

theorem vanish (h : ∀ i j : ℕ, i*j=n → A₀ i ≠ 0 → B₀ j ≠ 0 → False) :
    (A₀*B₀) n = 0 := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun d j => A₀ d * B₀ j)]
  refine sum_eq_zero fun d hd => ?_
  by_contra hn
  exact h _ _ (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd))
    (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)

theorem Valid.join (h₁ : p₁.Valid T K) (h₂ : p₂.Valid T K)
    (ht : 1 ≤ T) (hk : Bounds (T^16) K) : (Factor.join p₁ p₂).Valid T K := by
  have hp := hk.pos
  have ha := zero_lt_one.trans_le h₁.one
  have hb := zero_lt_one.trans_le h₂.one
  refine ⟨one_le_mul_of_one_le_of_one_le h₁.one h₂.one,?_,?_,?_⟩
  · intro n hn
    refine vanish fun i j he hi hj => ?_
    have hi' : p₁.scale ≤ i := le_of_not_gt (fun h => hi (h₁.below i h))
    have hj' : p₂.scale ≤ j := le_of_not_gt (fun h => hj (h₂.below j h))
    exact not_lt.mpr ((mul_le_mul hi' hj' hb.le (by positivity)).trans_eq
      (by rw [← Nat.cast_mul,he])) hn
  · intro n hn
    refine vanish fun i j he hi hj => ?_
    have hi' : (i:ℝ) ≤ 2^p₁.degree*p₁.scale := le_of_not_gt (fun h => hi (h₁.above i h))
    have hj' : (j:ℝ) ≤ 2^p₂.degree*p₂.scale := le_of_not_gt (fun h => hj (h₂.above j h))
    apply not_lt.mpr _ hn
    rw [← he,Nat.cast_mul]
    refine (mul_le_mul hi' hj' (by positivity) (by positivity)).trans ?_
    change _ ≤ (2:ℝ)^(p₁.degree+p₂.degree+1)*(p₁.scale*p₂.scale)
    rw [pow_succ,pow_add]
    linarith only [show 0 ≤ (2:ℝ)^p₁.degree*2^p₂.degree*p₁.scale*p₂.scale by positivity]
  · intro n hn hn'
    change |(p₁.fn*p₂.fn) n| ≤ K^(p₁.degree+p₂.degree+1)
    rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
      (fun d j => p₁.fn d * p₂.fn j)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hd := hk.small hn (hn'.trans (le_self_pow₀ ht (by decide)))
    calc
      _ ≤ ∑ _ ∈ n.divisors, K^p₁.degree * K^p₂.degree := by
        refine sum_le_sum fun d hd => ?_
        have h₀ := Nat.pos_of_mem_divisors hd
        have hle := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)
        rw [abs_mul]
        exact mul_le_mul (h₁.bound d h₀ ((Nat.cast_le.mpr hle).trans hn'))
          (h₂.bound _ (Nat.div_pos hle h₀) ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hn'))
          (abs_nonneg _) (by positivity)
      _ ≤ K*(K^p₁.degree*K^p₂.degree) := by rw [sum_const,nsmul_eq_mul]; gcongr
      _ = _ := by rw [pow_succ',pow_add]
end Factor

end Sift


end
end PrimeVariance
