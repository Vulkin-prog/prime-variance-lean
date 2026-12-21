module

public import PrimeVariance.LongScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Costs for the two choices of the short cutoff -/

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

theorem price_absorb (hk : 64 ≤ K) :
    16384*K^8 ≤ K^16 ∧ 256*K^6 ≤ K^16 := by
  have he : 0 ≤ K := by linarith
  constructor
  · rw [show K^16 = K^8*K^8 by ring]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (16384:ℝ) ≤ 64^8).trans
      (pow_le_pow_left₀ (by norm_num) hk 8)) (by positivity)
  · rw [show K^16 = K^10*K^6 by ring]
    exact mul_le_mul_of_nonneg_right ((by norm_num : (256:ℝ) ≤ 64^10).trans
      (pow_le_pow_left₀ (by norm_num) hk 10)) (by positivity)

def pairedCost (K S E Y Δ N : ℝ) :=
  K^2*(Y*Δ)*(N*√(S*E)+space S E)

namespace Scales
variable (h : Scales T Z Y S E Δ R)
include h

theorem price_medium (hk : 64 ≤ K) (hs : S*R^2 ≤ Z) (hl : R^2 ≤ S)
    (hn : 1 ≤ N) (hm : N ≤ M) (hu : M ≤ T/Z) (hp : M*N ≤ T) :
    64*(M+space S E)*(pointBound K S E ^ 2*(64*(N+space S E)))*K^4 ≤
      boxBound K T S E Δ R ^ 2 := by
  have hr := h.rpos
  have hd := h.dpos
  have he := h.epos
  have hz := h.zpos
  have h₀ := h.spos
  have ht := h.tpos
  have hy := h.ypos
  rw [pointBound,mul_pow,Real.sq_sqrt (by positivity),boxBound,div_pow,le_div_iff₀ (by positivity)]
  have he' : (K^8*√T*S*Δ*E)^2 = K^16*(T*S^2*E^2*Δ^2) := by
    rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt ht.le]
    ring
  rw [he']
  calc
    _ = 4096*K^8*S*E * ((M+space S E)*(N+space S E)*R^2) := by ring
    _ ≤ 4096*K^8*S*E * (4*T*S*E*Δ^2) :=
      mul_le_mul_of_nonneg_left (h.medium_box hs hl hn hm hu hp) (by positivity)
    _ = 16384*K^8*(T*S^2*E^2*Δ^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (price_absorb hk).1 (by positivity)

theorem price_long (hk : 64 ≤ K) (hs : Z ≤ S*R^2)
    (hn : 1 ≤ N) (hm : N ≤ M) (hu : M ≤ T/(Y*R^8)) (hp : M*N ≤ T) :
    64*(M+space S E)*(pairedCost K S E Y Δ N)*K^4 ≤ boxBound K T S E Δ R ^ 2 := by
  have hr := h.rpos
  have hd := h.dpos
  have he := h.epos
  have hz := h.zpos
  have h₀ := h.spos
  have ht := h.tpos
  have hy := h.ypos
  rw [pairedCost,boxBound,div_pow,le_div_iff₀ (by positivity),mul_pow (K^8*√T*S*Δ),
    mul_pow (K^8*√T*S),mul_pow (K^8*√T),mul_pow (K^8),Real.sq_sqrt ht.le]
  calc
    _ = 64*K^6*((M+space S E)*(N*√(S*E)+space S E)*(Y*Δ)*R^2) := by ring
    _ ≤ 64*K^6*(4*T*S^2*E^2*Δ^2) :=
      mul_le_mul_of_nonneg_left (h.long_box hs hn hm hu hp) (by positivity)
    _ = 256*K^6*(T*S^2*E^2*Δ^2) := by ring
    _ ≤ K^16*(T*S^2*E^2*Δ^2) := mul_le_mul_of_nonneg_right (price_absorb hk).2 (by positivity)
    _ = _ := by ring

end Scales

end Vaughan


end
end PrimeVariance
