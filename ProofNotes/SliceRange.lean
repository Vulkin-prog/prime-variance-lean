module

public import ProofNotes.SliceExponent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform scales for the density argument -/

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

/-- A common power loss controls the number of slices, their two estimates,
and the elementary divisor, harmonic and dyadic sums. -/
structure Parameters (X K P v τ z : ℝ) : Prop where
  height : 4 ≤ X
  big : 128 ≤ K
  power : K = X^z
  positive : 0 < z
  small : z ≤ 1/10000
  start : 1 ≤ P
  bound : P ≤ X^v
  lower : 1/3 ≤ v
  upper : v ≤ 2/5
  root : TauEq v τ
  control : Bounds (2*X) K

def allowance (X v τ z : ℝ) : ℝ := X^(exponent v τ + 768*z)

section
variable (h : Parameters X K P v τ z)
include h

theorem Parameters.one : 1 ≤ X := by linarith [h.height]
theorem Parameters.pos : 0 < X := zero_lt_one.trans_le h.one
theorem Parameters.kpos : 0 < K := h.control.pos
theorem Parameters.ppos : 0 < P := zero_lt_one.trans_le h.start

theorem Parameters.allowance_one : 1 ≤ allowance X v τ z := by
  apply Real.one_le_rpow h.one
  unfold exponent
  linarith [h.lower,h.root.1.1,h.positive]

theorem Parameters.half : 2*P ≤ X := by
  have hx := h.pos
  have hs : P ≤ √X := by
    rw [Real.sqrt_eq_rpow]
    exact h.bound.trans (Real.rpow_le_rpow_of_exponent_le h.one (by linarith [h.upper]))
  have := Real.sq_sqrt hx.le
  nlinarith [h.height,Real.sqrt_nonneg X]

theorem Parameters.large_band (hQ : √X ≤ Q) (hS : 0 ≤ S) (hl : Q ≤ K^480*S^2) :
    X^((1:ℝ)/5) ≤ S := by
  have hx := h.pos
  have hk := h.kpos
  apply le_of_sq_le_sq _ hS
  apply le_of_mul_le_mul_left _ (show 0 < K^480 by positivity)
  refine le_trans ?_ (hQ.trans hl)
  rw [h.power,← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le,
    ← Real.rpow_add hx,Real.sqrt_eq_rpow]
  apply Real.rpow_le_rpow_of_exponent_le h.one
  push_cast
  linarith [h.small]

theorem Parameters.sparse_scale (hb : β ≤ 1) (hβ : τ+384*z ≤ β)
    (hs : X^((1:ℝ)/5) ≤ S) (hu : S ≤ P) :
    X^β * S^(2*ingham β) ≤ X/K^48 * √S := by
  have hx := h.pos
  have hS : 0 < S := (by positivity : 0 < X^((1:ℝ)/5)).trans_le hs
  have hpass (w : ℝ) (hw : sparsePower w β ≤ 1-48*z)
      (hcomp : S^(2*ingham β - 1/2) ≤ (X^w)^(2*ingham β - 1/2)) :
      X^β * S^(2*ingham β) ≤ X/K^48 * √S := by
    have hh := Real.rpow_le_rpow_of_exponent_le h.one hw
    unfold sparsePower at hh
    rw [mul_comm _ w,Real.rpow_add hx,Real.rpow_mul hx.le,Real.rpow_sub hx,Real.rpow_one,
      mul_comm (48:ℝ) z,← Nat.cast_ofNat (R := ℝ) (n := 48), Real.rpow_mul_natCast hx.le,← h.power] at hh
    have hm := (mul_le_mul_of_nonneg_left hcomp (by positivity : 0 ≤ X^β)).trans hh
    rw [Real.rpow_sub hS,← Real.sqrt_eq_rpow,← mul_div_assoc] at hm
    exact (div_le_iff₀ (by positivity : 0 < √S)).mp hm
  rcases le_total (1/2) (2*ingham β) with h₁|h₁
  · apply hpass v
    · linarith only [sparse_end h.lower h.root (by linarith [h.positive] : 0 ≤ 384*z) hb hβ]
    exact Real.rpow_le_rpow hS.le (hu.trans h.bound) (sub_nonneg.mpr h₁)
  · apply hpass (1/5)
    · linarith [reversed_gap h₁ hb,h.small]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hs (sub_nonpos.mpr h₁)

theorem Parameters.dense_scale (hb : β ∈ Set.Icc (1/2:ℝ) 1) (hβ : β ≤ τ+384*z)
    (ha : 1 ≤ A) : (X^β)^2 * (4*P*A)^(2*ingham β) ≤
      16*A^2*X^2*allowance X v τ z/P := by
  have hx := h.pos
  have hp := h.ppos
  have ha' := zero_lt_one.trans_le ha
  have hr := ingham_range hb
  have hn : 0 ≤ 2*ingham β := by linarith [hr.1]
  have hf : 2*ingham β ≤ (↑(2:ℕ) : ℝ) := by push_cast; linarith [hr.2]
  have h₁ : (4*A)^(2*ingham β) ≤ 16*A^2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 4*A) hf).trans_eq ?_
    rw [Real.rpow_natCast]
    ring
  have h₂ : (X^β)^2 * P^(1+2*ingham β) ≤ X^2*allowance X v τ z := by
    have hu := dense_end h.lower h.upper h.root (by linarith [h.positive] : 0 ≤ 384*z) hb.2 hβ
    have h₀ : β*(↑(2:ℕ) : ℝ) + v*(1+2*ingham β) ≤ (↑(2:ℕ) : ℝ) + (exponent v τ + 768*z) := by
      unfold densePower at hu
      push_cast
      linarith
    have he := Real.rpow_le_rpow_of_exponent_le h.one h₀
    rw [Real.rpow_add hx,Real.rpow_mul_natCast hx.le,Real.rpow_mul hx.le,
      Real.rpow_add hx,Real.rpow_natCast] at he
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le h.bound (by linarith))
      (sq_nonneg _)).trans he
  rw [le_div_iff₀ hp,show 4*P*A = 4*A*P by ring,Real.mul_rpow (by positivity) hp.le]
  rw [Real.rpow_add hp,Real.rpow_one] at h₂
  have hm := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  linarith only [hm]

end

end
end PrimeVariance.DensityProof
