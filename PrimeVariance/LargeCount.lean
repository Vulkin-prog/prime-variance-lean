module

public import PrimeVariance.AbsoluteRows
public import PrimeVariance.ExceptionalTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a first absolute moment to a count of large rows -/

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

theorem absorb_large (hk : 128 ≤ K) (hw : 0 ≤ W₀) (hx : 0 ≤ x)
    (h : x ≤ 2*K^32*(x/K^40 + K^420*√x*√W₀)) :
    x ≤ K^906*W₀ := by
  have hK : 1 ≤ K := by linarith
  have hk' := zero_lt_one.trans_le hK
  rcases hx.eq_or_lt with rfl|hx
  · positivity
  have ha : 2*K^32*(x/K^40) ≤ x/2 := by
    have hu := (by linarith : 4 ≤ K).trans (le_self_pow₀ hK (by decide : 8 ≠ 0))
    field_simp
    linarith only [hu]
  rw [mul_add] at h
  have hb : x ≤ 4*K^452*√x*√W₀ := by linarith only [ha,h]
  have hc : x ≤ K^453*√x*√W₀ := by
    rw [pow_succ' K 452]
    exact hb.trans (by gcongr; linarith)
  apply le_of_mul_le_mul_right _ hx
  refine le_trans (b := (K^453*√x*√W₀)^2) (by rw [← sq]; gcongr) ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt hw,← pow_mul]
  norm_num
  exact le_of_eq (by ring)

theorem charge_count (hk : 128 ≤ K) (hw : 0 ≤ W₀) (hx : 0 < X) (hd : 0 < d)
    (h : U₀.card * (d*(X/K^4)) ≤ K^28*(2*X) * charge K W₀ d U₀) :
    (U₀.card:ℝ) ≤ K^906 * W₀ * (1/d) := by
  have hK : 0 < K := by linarith
  let z := d*(U₀.card:ℝ)
  have he : charge K W₀ d U₀ = z/K^40 + K^420*√z*√W₀ := by
    rw [charge,show z = d*(U₀.card:ℝ) from rfl,Real.sqrt_mul (by positivity)]
    ring
  have ha : z ≤ K^906 * W₀ := by
    have hz : 0 ≤ z := by unfold z; positivity
    apply absorb_large hk hw hz
    rw [← he]
    apply le_of_mul_le_mul_right _ (show 0 < X/K^4 by positivity)
    apply le_trans (le_of_eq (by unfold z; ring : z*(X/K^4) = U₀.card * (d*(X/K^4))))
    exact h.trans_eq (by field_simp)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  exact ha

open Translate

def largeRows (X K Q : ℝ) (I : Finset ℕ) (b : ℕ → ℂ) (F : ℝ → ℂ)
    (Φ : 𝓢(ℝ,ℂ)) (c : Sign) (d e : ℕ) :=
  (initial (factorLength Q d)).filter fun (r : ℕ) => Q ≤ (d:ℝ)*r ∧ (d:ℝ)*r ≤ X ∧
    d*(X/K^4) < ‖expandCells r e (shiftsBox (4*(X/r))) c (initial (2*X))
      (mangoldtWeight (sample F 0 X)) (translate Φ 0 X) I b‖



namespace Setup
variable (ob : Setup X P₀ P Q A K W₀ I b F₀ Φ)
include ob

theorem large_count (hd : d ∈ initial (2*Q)) (he : e ∈ d.divisors) (c : Sign) :
    ((largeRows X K Q I b F₀ Φ c d e).card:ℝ) ≤ K^906 * W₀ * (1/d) := by
  obtain ⟨hd',hdQ⟩ := within_initial _ _ hd
  have rr : Grouped X Q d (largeRows X K Q I b F₀ Φ c d e) := ⟨hd',hdQ,
    fun r hr => within_initial _ r (mem_filter.mp hr).1,fun _ hr => (mem_filter.mp hr).2.1,
    fun _ hr => (mem_filter.mp hr).2.2.1⟩
  apply charge_count ob.large (zero_le_one.trans ob.quality.one) ob.regime.Xpos hd'
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (ob.absolute_rows rr he c)
  exact sum_le_sum fun _ hr => (mem_filter.mp hr).2.2.2.le

end Setup

end Sift


end
end PrimeVariance
