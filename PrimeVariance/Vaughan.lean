module

public import PrimeVariance.LinearCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite weighted form of Vaughan’s method -/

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

structure Method (F : Finset ι) (w : ι → ℝ) (ω : ι → ℕ → ℂ) (D T U K B C : ℝ) : Prop where
  height : 1 ≤ T
  cutoff : 1 ≤ U
  large : 4 ≤ K
  logarithm : Real.log T ≤ K
  linear : 0 ≤ B
  bilinear : 0 ≤ C
  weight : ∀ i ∈ F, 0 ≤ w i
  unit : ∀ i ∈ F, ∀ n : ℕ, ‖ω i n‖ ≤ 1
  sieve : PolynomialSieve F ω D
  partial_bound : Prefix F ω B
  boxes : Boxes F w ω T U K C

namespace Method
variable (h : Method F w ω D T U K B C)
include h

theorem depth_bound : (depth T:ℝ)+1 ≤ K^2 := depth_le h.height h.large h.logarithm

theorem ones_ok : Extend ones T K := by
  intro n hn _
  rw [one_real hn,abs_one]
  linarith [h.large]

theorem log_ok : Extend ArithmeticFunction.log T K := by
  intro n hn ht
  rw [log_apply,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn))]
  exact (Real.log_le_log (by positivity) ht).trans h.logarithm

theorem low_prime (hz : 1 ≤ Z) (hzu : Z^2 ≤ T/U) (hj : (j:ℝ) ≤ T) :
    total F w (twistAt (low Z Λ) j ω) ≤ 2*K^6*C*√T := by
  have he : 1 ≤ T/U := (one_le_pow₀ hz).trans hzu
  have hh : Short (1 : ArithmeticFunction ℝ) (T/U) := by
    intro n hn
    have hn' : 1 < n := by exact_mod_cast he.trans_lt hn
    simp [hn'.ne']
  have hi : Extend (1 : ArithmeticFunction ℝ) T K := by
    intro n _ _
    rw [ArithmeticFunction.one_apply]
    split <;> simp only [abs_zero,abs_one] <;> linarith [h.large]
  have hl : Extend (low Z Λ) T K := by
    intro n hn ht
    rw [low_apply]
    split
    · rw [abs_of_nonneg vonMangoldt_nonneg]
      exact vonMangoldt_le_log.trans ((Real.log_le_log (by positivity) ht).trans h.logarithm)
    · rw [abs_zero]
      linarith [h.large]
  simpa only [mul_one] using Boxes.convolution h.boxes h.weight h.bilinear h.depth_bound h.height
    h.cutoff hl hi (Or.inl ((low_short _ Z).mono ((le_self_pow₀ hz
      (by decide : 2 ≠ 0)).trans hzu))) (Or.inl hh) hj

theorem split (hs : Short A₀ (T/U)) (ha : Extend A₀ T K) (hb : Extend B₀ T K)
    (hp : Simple B₀ T K) (hj : (j:ℝ) ≤ T) :
    total F w (twistAt (A₀*B₀) j ω) ≤
      (∑ i ∈ F, w i) * (2*U*B*K^2) + 2*K^6*C*√T := by
  have hk : 0 ≤ K := by linarith [h.large]
  have he : A₀ * B₀ = low U A₀ * B₀ + high U A₀ * B₀ := by
    rw [← add_mul,low_add_high]
  have hu : Short (high U A₀) (T/U) := by
    intro n hn
    rw [high_apply,hs n hn]
    simp
  rw [he,show twistAt (low U A₀ * B₀ + high U A₀ * B₀) j ω =
      fun i => _ from funext (twistAt_add _ _ _ _)]
  exact (total_add h.weight _ _).trans (add_le_add
    (typeI h.sieve h.weight h.unit h.partial_bound h.linear hk (zero_le_one.trans h.cutoff) ha hp hj)
    (Boxes.convolution h.boxes h.weight h.bilinear h.depth_bound h.height h.cutoff
      (ha.high hk U) hb (Or.inl hu) (Or.inr (high_long _ _)) hj))

theorem estimate (hu : U ≤ Z) (hz : Z^2 ≤ T/U) (hj : (j:ℝ) ≤ T) :
    total F w (twistAt Λ j ω) ≤
      4*K^2*(U*B*(∑ i ∈ F, w i)) + 8*K^6*C*√T := by
  have he := h.cutoff.trans hu
  have hk : 1 ≤ K := by linarith [h.large]
  have h₀ := zero_le_one.trans he
  have hl : Extend (low Z muReal) T K := fun n _ _ => (low_mu _ n).trans hk
  have hg : Extend (grouped Z) T K := fun n hn hn' => (grouped_bound _ _).trans
    ((Real.log_le_log (by positivity) hn').trans h.logarithm)
  have hd : Extend (high Z muReal) T K := fun n _ _ => (high_mu _ n).trans hk
  have hr : Extend (remainder Z) T K := fun n hn hn' => (remainder_bound _ _).trans
    ((Real.log_le_log (by positivity) hn').trans h.logarithm)
  have hs : Short (grouped Z) (T/U) :=
    fun _ hn => grouped_vanish h₀ (hz.trans_lt hn)
  have hv : Long (remainder Z) U := fun _ hn => remainder_vanish (hn.trans hu)
  have h₁ := h.low_prime he hz hj
  have h₂ := h.split ((low_short _ Z).mono ((le_self_pow₀ he (by decide : 2 ≠ 0)).trans hz))
    hl h.log_ok (simple_log (zero_le_one.trans hk) h.logarithm) hj
  have h₃ := h.split hs hg h.ones_ok (simple_ones _ hk) hj
  have h₄ := Boxes.convolution h.boxes h.weight h.bilinear h.depth_bound h.height h.cutoff hd hr
    (Or.inr hv) (Or.inr ((high_long _ _).mono hu)) hj
  rw [identity Z]
  simp only [funext (twistAt_add _ _ _ _),funext (twistAt_sub _ _ _ _)]
  refine (total_add h.weight _ _).trans ((add_le_add
    ((total_sub h.weight _ _).trans (add_le_add
      ((total_add h.weight _ _).trans (add_le_add h₁ h₂)) h₃)) h₄).trans_eq ?_)
  ring

end Method

end Vaughan


end
end PrimeVariance
