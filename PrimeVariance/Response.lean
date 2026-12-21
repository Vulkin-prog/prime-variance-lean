module

public import PrimeVariance.SplitPrimes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sparse and dense terms of the adjoint character sum -/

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
variable {N₀ u₀ t₀ s₀ h₀ l₀ : ℕ} {U₀ : Finset ℕ} {Q : ℝ} {F₀ : ℝ → ℂ}
variable {z₀ z₁ z₂ : ∀ i : ℕ, DC (i*a) → ℂ}

def response (s : Finset ℕ) {a : ℕ} (f g : ∀ i : ℕ, DC (i*a) → ℂ) (r : ℕ) :=
  ∑ i ∈ s, ∑ χ ∈ primitive (i*a), f i χ * g i χ * conj (χ r)

def penalty (K W : ℝ) (U : Finset ℕ) :=
  (U.card:ℝ)/K^40 + K^420*√W*√(U.card)

theorem penalty_nonneg (K W : ℝ) (U : Finset ℕ) : 0 ≤ penalty K W U := by
  unfold penalty
  positivity

theorem response_add (s : Finset ℕ) (f g h : ∀ i : ℕ, DC (i*a) → ℂ) (r : ℕ) :
    response s f (fun i χ => g i χ + h i χ) r =
      response s f g r + response s f h r := by
  simp only [response,mul_add,add_mul,sum_add_distrib]

theorem response_sparse (hc : 0 ≤ C)
    (hz : ∀ i ∈ s, ∀ χ ∈ primitive (i*a), ‖z₀ i χ‖ ≤ C)
    (h : ∑ i ∈ s, ∑ χ ∈ primitive (i*a), ‖z₁ i χ‖ ≤ B) (U : Finset ℕ) :
    ∑ r ∈ U, ‖response s z₀ z₁ r‖ ≤ U.card*(C*B) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun r _ => le_trans ?_ (mul_le_mul_of_nonneg_left h hc)
  rw [mul_sum]
  refine norm_sum_le_of_le _ fun i hi => ?_
  rw [mul_sum]
  refine norm_sum_le_of_le _ fun χ hχ => ?_
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)).trans
    (mul_le_mul_of_nonneg_right (hz i hi χ hχ) (norm_nonneg _))

theorem response_dense (hs : Band s S a e) (ha : 0 < a) (he : 0 < e)
    (hr : 1 ≤ R) (hu : Within U₀ R)
    (hz : ∀ i ∈ s, ∀ χ ∈ primitive (i*a), ‖z₀ i χ‖ ≤ C)
    (h : ∑ i ∈ s, ∑ χ ∈ primitive (i*a), ‖z₂ i χ‖^2 ≤ B) :
    (∑ r ∈ U₀, ‖response s z₀ z₂ r‖)^2 ≤ U₀.card*((28*R + 16*(2*S)^2*e)*(C^2*B)) := by
  have hr' := zero_lt_one.trans_le hr
  have hp := zero_lt_one.trans_le hs.lower
  have h₁ : Within s (2*S) := fun i hi =>
    ⟨by exact_mod_cast (hs.lower.trans (hs.bounds _ hi).1),(hs.bounds _ hi).2⟩
  have h₂ := sum_mul_sq_le_sq_mul_sq U₀ (fun _ => (1:ℝ))
    (fun r => ‖response s z₀ z₂ r‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h₂
  refine h₂.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hg := adjoint ha hs.divides he (by positivity) h₁ hr hu (fun i χ => z₀ i χ*z₂ i χ)
  refine hg.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  refine sum_le_sum fun χ hχ => ?_
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hz i hi χ hχ) 2) (sq_nonneg _)

theorem adjoint_price (hk : 128 ≤ K) (hr : R ≤ 2*K^480*S^2) (he : 1 ≤ E) :
    28*R + 16*(2*S)^2*E ≤ K^481*S^2*E := by
  have hk' : 1 ≤ K := by linarith
  have ht := le_mul_of_one_le_left (show 0 ≤ S^2*E by positivity) (one_le_pow₀ (n := 480) hk')
  have hx := le_mul_of_one_le_right (show 0 ≤ K^480*S^2 by positivity) he
  have hc := mul_le_mul_of_nonneg_right hk (show 0 ≤ K^480*S^2*E by positivity)
  linarith only [hr,ht,hx,hc,show 0 ≤ K^480*S^2*E by positivity]


theorem response_prime (hq : PrimeSplit T S K W₀ s a e j) (hs : Band s S a e)
    (ha : 0 < a) (he : 0 < e) (hw : 0 ≤ W₀) (ht : 0 ≤ T) (hk : 128 ≤ K)
    (hr : 1 ≤ R) (hu : Within U₀ R) (hr' : R ≤ 2*K^480*S^2)
    (hc : 0 ≤ C) (hz : ∀ i ∈ s, ∀ χ ∈ primitive (i*a), ‖z₀ i χ‖ ≤ C) :
    ∑ r ∈ U₀, ‖response s z₀ (fun _ χ => twist (Icc 1 j) Λ χ) r‖ ≤
      C*T*√S*e * penalty K W₀ U₀ := by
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
  exact (add_le_add hx hy).trans_eq (by unfold penalty; ring)

end Sift

end
end PrimeVariance
