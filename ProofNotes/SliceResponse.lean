module

public import ProofNotes.SliceSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Use the extra square root of e only in the pointwise part -/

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
variable {C W α : ℝ} {U₀ : Finset ℕ} {N₀ : ℕ} {c : Sign}
variable {z₀ : ∀ i : ℕ, DC (i*a) → ℂ}
open Translate

/-- The extra square root of e is confined to the first summand. It is
absorbed by the factor d in the threshold, since e divides d. -/
def price (K W : ℝ) (e : ℕ) (U : Finset ℕ) :=
  √e * ((U.card:ℝ)/K^40) + K^420*√W*√(U.card)

theorem price_nn (K W : ℝ) (e : ℕ) (U : Finset ℕ) : 0 ≤ price K W e U := by
  unfold price
  positivity

theorem price_le (hd : 0 < d) (he : e ∈ d.divisors) :
    √e * price K W₀ e U₀ ≤ charge K W₀ d U₀ := by
  have he' : (e:ℝ) ≤ d := Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors he))
  rw [price,charge,mul_add,← mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact add_le_add (mul_le_mul_of_nonneg_right he' (by positivity))
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt he') (by positivity))

/-- The adjoint estimate of Sift.response_prime with a factor-dependent
dense bound and the modified pointwise contribution. -/
theorem prime_response (hq : Split T S K W₀ s a e j) (hs : Band s S a e)
    (ha : 0 < a) (he : 0 < e) (hw : 0 ≤ W₀) (ht : 0 ≤ T) (hk : 128 ≤ K)
    (hr : 1 ≤ R) (hu : Within U₀ R) (hr' : R ≤ 2*K^480*S^2)
    (hc : 0 ≤ C) (hz : ∀ i ∈ s, ∀ χ ∈ primitive (i*a), ‖z₀ i χ‖ ≤ C) :
    ∑ r ∈ U₀, ‖response s z₀ (fun _ χ => twist (Icc 1 j) Λ χ) r‖ ≤
      C*T*√S*e * price K W₀ e U₀ := by
  obtain ⟨x,y,hxy,h₁,h₂⟩ := hq
  have hp := zero_lt_one.trans_le hs.lower
  have hk' : 1 ≤ K := by linarith
  have hk₀ := zero_lt_one.trans_le hk'
  have hx := response_sparse hc hz h₁ U₀
  have hy : ∑ r ∈ U₀, ‖response s z₀ y r‖ ≤ C*T*√S*e * (K^420*√W₀*√(U₀.card)) := by
    apply le_of_sq_le_sq _ (by positivity)
    have h' := response_dense hs ha he hr hu hz h₂
    have H := adjoint_price hk hr' (by exact_mod_cast he : (1:ℝ) ≤ e)
    refine h'.trans ?_
    have hb : K^481 ≤ K^508 := pow_le_pow_right₀ hk' (by decide)
    calc
      _ ≤ U₀.card*(K^508*S^2*e*(C^2*(K^332*T^2*W₀*e/S))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (H.trans (by gcongr)) (by positivity)) (by positivity)
      _ = _ := by
        simp only [mul_pow,Real.sq_sqrt hp.le,Real.sq_sqrt hw,Real.sq_sqrt (Nat.cast_nonneg _)]
        field_simp
  have heq : (fun (i : ℕ) (χ : DC (i*a)) => twist (Icc 1 j) Λ χ) =
      fun i χ => x i χ + y i χ := funext fun _ => funext (hxy _)
  rw [heq]
  simp_rw [response_add]
  refine (sum_le_sum (fun r _ => norm_add_le (response s z₀ x r) (response s z₀ y r))).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add hx hy).trans_eq (by unfold price; ring)
end
end PrimeVariance.DensityProof
