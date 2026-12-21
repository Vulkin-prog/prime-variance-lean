module

public import PrimeVariance.UniformShifts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit losses for a family of primitive twists -/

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
variable {E Δ : ℝ}

structure Allowance (T A K : ℝ) : Prop where
  length : 2 ≤ T
  large : 64 ≤ K
  logarithm : Real.log T ≤ K
  fixed : 16*A ≤ K
  loss : ∃ δ B : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ B ∧
    (∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ B*(n:ℝ)^δ) ∧
    448*B*A^2 ≤ K ∧ (T^3)^δ ≤ K

namespace Allowance
variable (h : Allowance T A K)
include h

theorem conductor_price [NeZero q] (he : S*E ≤ T^2) (hq : (q:ℝ) ≤ 2*(S*E)) :
    √q * (1+Real.log q) ≤ 8*K*√(S*E) := by
  have ht := h.length
  have hk := h.large
  have hq' := NeZero.pos q
  have hs : 0 ≤ S*E := by linarith [(Nat.cast_nonneg (α := ℝ) q)]
  have hl : (q:ℝ) ≤ T^3 := by
    calc
      _ ≤ 2*T^2 := by linarith
      _ ≤ T*T^2 := by gcongr
      _ = T^3 := by ring
  have hℓ := Real.log_le_log (by positivity) hl
  rw [Real.log_pow] at hℓ
  norm_num at hℓ
  have hu : √q ≤ 2*√(S*E) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hs]
    linarith
  calc
    _ ≤ 2*√(S*E)*(4*K) := by
      exact mul_le_mul hu (by linarith [h.logarithm])
        (by linarith [Real.log_nonneg (show 1 ≤ (q:ℝ) by exact_mod_cast hq')]) (by positivity)
    _ = _ := by ring

theorem partial_bound [NeZero q] (hp : χ.IsPrimitive) (hq : q ≠ 1)
    (he : S*E ≤ T^2) (hu : (q:ℝ) ≤ 2*(S*E)) (j : ℕ) :
    ‖∑ n ∈ Ioc 0 j, χ n‖ ≤ pointBound K S E := by
  have hk := h.large
  apply (norm_sum_le_of_isPrimitive hp hq j).trans
  refine (h.conductor_price he hu).trans ?_
  unfold pointBound
  exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)

theorem point [NeZero q] (hp : χ.IsPrimitive) (hq : q ≠ 1)
    (he : S*E ≤ T^2) (hu : (q:ℝ) ≤ 2*(S*E)) (hH : 0 < H) (hw : Profile W A) :
    ‖Ksum W H χ‖ ≤ pointBound K S E := by
  have hk := h.large
  have ha := hw.nn
  apply (smooth_prefix hp hq ha hw.direct hH).trans
  apply (mul_le_mul_of_nonneg_left (h.conductor_price he hu) (by positivity : 0 ≤ 2*A)).trans
  rw [pointBound,← mul_assoc,show 2*A*(8*K) = 16*A*K by ring,sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h.fixed (by linarith)) (Real.sqrt_nonneg _)

theorem paired {C : ℝ} {m : ι → ℕ} [∀ i, NeZero (m i)] (χ : ∀ i, DC (m i))
    (hs : PolynomialSieve F (fun i n => χ i n) (space S E))
    (hp : ∀ i ∈ F, (χ i).IsPrimitive) (hq : ∀ i ∈ F, m i ≠ 1)
    (hc : 0 < C) (hce : C ≤ S*E) (hu : S*E ≤ T^2)
    (hm : ∀ i ∈ F, C ≤ (m i : ℝ) ∧ (m i : ℝ) ≤ 2*C)
    (hH : 0 < H) (hD : H ≤ Y*Δ) (hw : Profile W A) (hn : 1 ≤ N) (hnt : N ≤ T) :
    Weighted F (fun i => ‖Ksum W H (χ i)‖) (fun i n => χ i n) N (pairedCost K S E Y Δ N) := by
  obtain ⟨δ,B,hδ,hδ₁,hB,hd,h₁,h₂⟩ := h.loss
  have hk := h.large
  have ht := h.length
  have hn' : 0 < N := by linarith
  have hD₀ := hs.nonneg
  have hE := hc.trans_le hce
  have hY := hH.trans_le hD
  have hB' : 0 < B := by linarith
  have hC : √C ≤ T := Real.sqrt_le_iff.mpr ⟨by linarith,hce.trans hu⟩
  have hX : (2*N*√C)^δ ≤ K := by
    refine le_trans (Real.rpow_le_rpow (by positivity) ?_ hδ.le) h₂
    exact (show 2*N*√C ≤ T*T*T by gcongr).trans_eq (by ring)
  intro s hN f
  have h₀ := Paired.estimate_of_steps hB hd hw.direct hw.dual hδ hδ₁
    χ hs hp hq hc hm hH (by linarith) hN f
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (h₀.trans ?_)
  · rw [norm_mul,mul_comm]
  have hm₀ := mass_nonneg s f
  have h₃ : 2*N*√C + space S E ≤ 2*(N*√(S*E)+space S E) := by
    linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hce) hn'.le]
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_
  rw [pairedCost]
  calc
    _ = 448*B*A^2 * (2*N*√C)^δ * H * (N*√(S*E)+space S E) * PrimeVariance.mass s f := by ring
    _ ≤ K*K*(Y*Δ) * (N*√(S*E)+space S E) * PrimeVariance.mass s f := by gcongr
    _ = _ := by ring

end Allowance

end Vaughan


end
end PrimeVariance
