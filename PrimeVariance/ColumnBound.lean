module

public import PrimeVariance.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A pointwise bound on a short sum with a prescribed gcd -/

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

theorem column_prefix (h : ∀ j : ℕ, ‖∑ n ∈ Ioc 0 j, χ n‖ ≤ B)
    (hm : 0 < m) (hh : h₀ ∣ m) (hK : ((m/h₀).divisors.card:ℝ) ≤ K) (j : ℕ) :
    ‖∑ n ∈ Icc 1 j, gate m h₀ n * conj (χ n)‖ ≤ K*B := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (h 0)
  rw [gate_sum hm hh]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK hb)
  rw [← nsmul_eq_mul,← sum_const]
  refine norm_sum_le_of_le _ fun g hg => ?_
  have hd := Nat.mul_pos (Nat.pos_of_mem_divisors hg) (Nat.pos_of_dvd_of_pos hh hm)
  rw [norm_mul,multiples hd,norm_mul,Complex.norm_conj,← map_sum,Complex.norm_conj]
  refine (mul_le_of_le_one_left (by positivity) (norm_moebius_le _)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans ?_)
  rw [show Icc 1 (j/(g*h₀)) = Ioc 0 (j/(g*h₀)) by ext; simp; omega]
  exact h _

theorem column_bound (hw : Column H A f) (hH : 1 ≤ H) (h : ∀ j : ℕ, ‖∑ n ∈ Ioc 0 j, χ n‖ ≤ B)
    (hm : 0 < m) (hh : h₀ ∣ m) (hK : ((m/h₀).divisors.card:ℝ) ≤ K) :
    ‖shortSum H m h₀ f χ‖ ≤ 2*A*(K*B) := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (h 0)
  have hk := (Nat.cast_nonneg _).trans hK
  have ha := hw.nn
  have hH' := zero_lt_one.trans_le hH
  have hs : (∑ j ∈ initial H, if j = ⌊H⌋₊ then A else A/H) ≤ 2*A := by
    apply (uniform_total (by positivity : 0 ≤ A/H) ha hH'.le (Nat.floor_le hH'.le)).trans_eq
    rw [mul_div_cancel₀ _ hH'.ne',two_mul]
  rw [shortSum_abel]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ K*B))
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun j hj => ?_
  rw [norm_mul]
  apply mul_le_mul _ (column_prefix h hm hh hK j) (norm_nonneg _) (by split <;> positivity)
  unfold edge
  split
  · exact hw.point j hj
  · exact hw.step j (mem_Ico.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.lt_of_ne ‹_›⟩)

structure Moving (T K P S W A R H : ℝ) (s : Finset ℕ) (a e t h : ℕ)
    (z : ∀ i : ℕ, DC (i*a) → ℂ) : Prop where
  size : Quality T P K W
  band : Band s S a e
  scale : S ≤ P
  large : 128 ≤ K
  upper : P ≤ T
  control : Bounds T K
  allowance : Allowance T A K
  R_one : 1 ≤ R
  H_one : 1 ≤ H
  compared : R ≤ 2*K^480*S^2
  apos : 0 < a
  epos : 0 < e
  ele : (e:ℝ) ≤ T
  tpos : 0 < t
  tle : (t:ℝ) ≤ T
  hdvd : h ∣ e*t
  coeff : ∀ i ∈ s, ∀ χ ∈ primitive (i*a), ‖z i χ‖ ≤ K^2/(S*t)

namespace Moving
variable (mv : Moving T K P S W₀ A R H s a e t₀ h₀ z₀)
include mv

theorem pointwise (hw : Column H C f) (hi : i ∈ s)
    (χ : DC (i*a)) (hχ : χ ∈ primitive (i*a)) :
    ‖z₀ i χ * shortSum H (e*t₀) h₀ f χ‖ ≤ K^6*C*√(S*e)/(S*t₀) := by
  have ht := mv.tpos
  have he := mv.epos
  have hs := zero_lt_one.trans_le mv.band.lower
  have hK := mv.control.pos
  have hc := hw.nn
  have hi' : 0 < i := by exact_mod_cast mv.band.lower.trans (mv.band.bounds i hi).1
  have : NeZero (i*a) := ⟨(Nat.mul_pos hi' mv.apos).ne'⟩
  have hh := Nat.mul_pos he ht
  have hH := Nat.pos_of_dvd_of_pos mv.hdvd hh
  have hd := mv.control.tau (Nat.div_pos (Nat.le_of_dvd hh mv.hdvd) hH)
    ((Nat.cast_le.mpr (Nat.div_le_self (e*t₀) h₀)).trans (by
      rw [Nat.cast_mul,sq]
      exact mul_le_mul mv.ele mv.tle (by positivity) mv.control.Xpos.le))
  have h₁ : S*(e:ℝ) ≤ T^2 := by
    rw [sq]
    exact mul_le_mul (mv.scale.trans mv.upper) mv.ele (by positivity) mv.control.Xpos.le
  have h₂ : ((i*a:ℕ):ℝ) ≤ 2*(S*e) := by
    rw [Nat.cast_mul,← mul_assoc]
    exact mul_le_mul (mv.band.bounds _ hi).2
      (Nat.cast_le.mpr (Nat.le_of_dvd he mv.band.divides)) (by positivity) (by positivity)
  have h := mv.allowance.partial_bound ((mem_primitive _).mp hχ) (mv.band.conductor i hi) h₁ h₂
  rw [norm_mul]
  refine (mul_le_mul (mv.coeff i hi χ hχ) (column_bound hw mv.H_one h hh mv.hdvd hd)
    (norm_nonneg _) (by positivity)).trans ?_
  unfold pointBound
  have hk : 2 ≤ K := by linarith [mv.large]
  calc
    _ ≤ K^2/(S*t₀)*(K*C*(K*(K^2*√(S*e)))) := by gcongr
    _ = _ := by ring

end Moving

end Sift


end
end PrimeVariance
