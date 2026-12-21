module

public import PrimeVariance.Bilinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Vaughan’s identity with sharp real cutoffs -/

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

open scoped zeta

abbrev muReal : ArithmeticFunction ℝ := moebius
abbrev ones : ArithmeticFunction ℝ := ζ

def low (Z : ℝ) (A : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n:ℝ) ≤ Z then A n else 0, by simp⟩

def high (Z : ℝ) (A : ArithmeticFunction ℝ) := A - low Z A

theorem low_apply (Z : ℝ) (A : ArithmeticFunction ℝ) (n : ℕ) :
    low Z A n = if (n:ℝ) ≤ Z then A n else 0 := rfl

theorem high_apply (Z : ℝ) (A : ArithmeticFunction ℝ) (n : ℕ) :
    high Z A n = if Z < (n:ℝ) then A n else 0 := by
  change A n - low Z A n = _
  rw [low_apply]
  split_ifs <;> linarith

theorem low_add_high (Z : ℝ) (A : ArithmeticFunction ℝ) : low Z A + high Z A = A := by
  rw [high,add_sub_cancel]

def grouped (Z : ℝ) := low Z muReal * low Z Λ
def remainder (Z : ℝ) := high Z Λ * ones

theorem identity (Z : ℝ) :
    Λ = low Z Λ + low Z muReal * ArithmeticFunction.log - grouped Z * ones +
      high Z muReal * remainder Z := by
  have h : muReal * ones = 1 := coe_moebius_mul_coe_zeta
  have hl : ArithmeticFunction.log = Λ * ones := vonMangoldt_mul_zeta.symm
  rw [grouped,remainder,hl,high,high]
  have he : muReal * ones * (Λ - low Z Λ) = Λ - low Z Λ := by rw [h,one_mul]
  linear_combination -he

theorem one_real (hn : 0 < n) : ones n = 1 := by
  simp [ones,natCoe_apply,zeta_apply,hn.ne']

theorem mu_bound (n : ℕ) : |muReal n| ≤ 1 := by
  rw [muReal,intCoe_apply,← Int.cast_abs]
  exact_mod_cast abs_moebius_le_one (n := n)

theorem low_mu (Z : ℝ) (n : ℕ) : |low Z muReal n| ≤ 1 := by
  rw [low_apply]
  split
  · exact mu_bound _
  · simp

theorem high_mu (Z : ℝ) (n : ℕ) : |high Z muReal n| ≤ 1 := by
  rw [high_apply]
  split
  · exact mu_bound _
  · simp

theorem grouped_bound (Z : ℝ) (n : ℕ) : |grouped Z n| ≤ Real.log n := by
  rw [grouped,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun d j => low Z muReal d * low Z Λ j),← vonMangoldt_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (low_mu _ _)).trans ?_
  rw [low_apply]
  split
  · exact le_of_eq (abs_of_nonneg vonMangoldt_nonneg)
  · rw [abs_zero]
    exact vonMangoldt_nonneg

theorem remainder_bound (Z : ℝ) (n : ℕ) : |remainder Z n| ≤ Real.log n := by
  rw [remainder,ones,coe_mul_zeta_apply,← vonMangoldt_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [high_apply]
  split
  · exact le_of_eq (abs_of_nonneg vonMangoldt_nonneg)
  · rw [abs_zero]
    exact vonMangoldt_nonneg

theorem remainder_vanish (hn : (n:ℝ) ≤ Z) : remainder Z n = 0 := by
  rw [remainder,ones,coe_mul_zeta_apply]
  refine sum_eq_zero fun d hd => ?_
  have h := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd))
  rw [high_apply,ite_eq_right (not_lt.mpr (h.trans hn))]

theorem grouped_vanish (hz : 0 ≤ Z) (hn : Z^2 < (n:ℝ)) : grouped Z n = 0 := by
  rw [grouped,ArithmeticFunction.mul_apply]
  refine sum_eq_zero fun i hi => ?_
  have he := (Nat.mem_divisorsAntidiagonal.mp hi).1
  rw [low_apply,low_apply]
  split_ifs with h₁ h₂ <;> simp
  have h := mul_le_mul h₁ h₂ (by positivity) hz
  rw [← Nat.cast_mul,he,← sq] at h
  exact False.elim (hn.not_ge h)

end Vaughan


end
end PrimeVariance
