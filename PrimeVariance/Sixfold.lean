module

public import PrimeVariance.DyadicFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform bound for products of up to six elementary factors -/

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

variable {p₁ p₂ p₃ p₄ p₅ p₆ : Factor} {G H₀ G₁ G₂ : List Factor}

theorem twist_mul (hs : PolynomialSieve F ω D) (A B : ArithmeticFunction ℝ)
    (j : ℕ) (i : ι) :
    twistAt (A*B) j ω i =
      ∑ n ∈ initial j, lift A n * ω i n * twistAt B (j/n) ω i := by
  rw [conv_eq,boxSum]
  exact sum_congr rfl fun n hn => linear_row hs A B j i (within_initial _ _ hn).1

theorem dyadic_eq (hs : PolynomialSieve F ω D) (A B : ArithmeticFunction ℝ)
    (hj : (j:ℝ) ≤ T) :
    twistAt (A*B) j ω =
      fun i => ∑ l ∈ range (depth T), twistAt (part T A l*B) j ω i := by
  ext1 i
  simp only [twist_mul hs]
  rw [sum_comm (s := range (depth T))]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hl,hu⟩ := within_initial _ _ hn
  rw [← sum_mul,← sum_mul]
  simp only [lift,← Complex.ofReal_sum,part_sum ((Nat.cast_nonneg _).trans hj)
    A hl (hu.trans hj)]

namespace Frame
variable (fr : Frame F ω T V E K W₀)
include fr

theorem many_pieces (hj₀ : 0 < j) (hj : (j:ℝ) ≤ T)
    (L : List (ArithmeticFunction ℝ)) (hl : ∀ A ∈ L, Elementary A T K V)
    (hg : ∀ p ∈ G, Admitted p T K V) (hd : degree G + 2*L.length ≤ 12) :
    FourthDual F (twistAt (L.prod * product G) j ω)
      ((K^8)^L.length*budget T W₀ E K) := by
  induction L generalizing G with
  | nil =>
    simp only [List.length_nil,mul_zero,add_zero] at hd
    simpa only [List.prod_nil,one_mul,List.length_nil,pow_zero] using fr.all_pieces hj₀ hj hg hd
  | cons A L ih =>
    rw [List.prod_cons,mul_assoc,dyadic_eq fr.sieve _ _ hj]
    have hn := fr.budget_nonneg
    have hk := fr.kpos
    have he (l : ℕ) (_ : l ∈ range (depth T)) :
        FourthDual F (twistAt (part T A l*(L.prod*product G)) j ω)
          ((K^8)^L.length*budget T W₀ E K) := by
      have hh := (hl A (by simp)).piece fr.control.one l
      have hh' : ∀ p ∈ dyadic T A l :: G, Admitted p T K V := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact hh
        · exact hg _ hp
      have hd' : degree (dyadic T A l :: G) + 2*L.length ≤ 12 := by
        simp only [degree_cons,dyadic,List.length_cons] at hd ⊢
        omega
      have hy := ih (G := dyadic T A l :: G) (fun B hB => hl _ (.tail _ hB)) hh' hd'
      rw [product_cons] at hy
      rw [mul_left_comm]
      exact hy
    refine (FourthDual.sum_uniform (by positivity) he).mono ?_
    have h' : (depth T:ℝ) ≤ K^2 := by linarith [fr.depth_maximum]
    rw [card_range,List.length_cons,pow_succ' (K^8) L.length,mul_assoc (K^8)]
    have hh : (depth T:ℝ)^4 ≤ K^8 :=
      (pow_le_pow_left₀ (by positivity) h' 4).trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right hh (by positivity)

theorem sixfold (hj₀ : 0 < j) (hj : (j:ℝ) ≤ T)
    (L : List (ArithmeticFunction ℝ)) (hl : ∀ A ∈ L, Elementary A T K V)
    (hd : L.length ≤ 6) :
    FourthDual F (twistAt L.prod j ω) (K^248*T^4*W₀*E^3) := by
  have he := fr.many_pieces hj₀ hj L hl (G := []) (by simp)
    (by simp only [degree,List.map_nil,List.sum_nil]; omega)
  rw [show product [] = 1 from rfl,mul_one] at he
  refine he.mono ?_
  have hi := pow_le_pow_right₀ (one_le_pow₀ (n := 8) fr.control.one) hd
  exact (mul_le_mul_of_nonneg_right hi fr.budget_nonneg).trans_eq (by unfold budget; ring)

theorem elementary_mu : Elementary (low V muReal) T K V :=
  ⟨fun n _ _ => (low_mu V n).trans fr.control.one,Or.inl (low_short _ _)⟩

theorem elementary_one : Elementary ones T K V := by
  refine ⟨?_,Or.inr (simple_ones _ fr.control.one)⟩
  intro n hn _
  rw [one_real hn,abs_one]
  exact fr.control.one

theorem elementary_log : Elementary ArithmeticFunction.log T K V := by
  have hlog := (Real.log_le_log fr.tpos
    (le_self_pow₀ fr.size.height (by decide : (16:ℕ) ≠ 0))).trans fr.control.log
  refine ⟨?_,Or.inr (simple_log fr.kpos.le hlog)⟩
  intro n hn ht
  rw [log_apply,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hn))]
  exact (Real.log_le_log (by positivity) ht).trans hlog
end Frame

end Sift


end
end PrimeVariance
