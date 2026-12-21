module

public import PrimeVariance.ShortPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Savings from both endpoints in Theorem 1.5 -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Height

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι κ : Type*} {F : Finset ι} {G : Finset κ} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G₀ V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o J b₁ b₂ l₁ l₂ r₁ r₂ : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {Λ₀ : ℕ → ℝ}
variable {W Φ : 𝓢(ℝ, ℂ)} {φ ψ : ℝ → ℂ}
variable {A₀ B₀ C₀ D₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ} {v₁ τ ρ ν ℓ₀ α : ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {t₀ i₀ j₀ : ℤ}

open MeasureTheory

open Vaughan Smooth
variable {h l₀ v₀ p₀ u₀ s₀ N₀ t₁ : ℕ} {k₀ : ℤ} {U₀ : Finset ℤ}

theorem cube_threshold_pow (hx : 0 < X) (hz : 0 < Z) : cubeThreshold X Z ^ 3 = X*Z := by
  rw [cubeThreshold, ← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem cube_saving (hx : 0 < X) (hz : 0 < Z) (hr : 1 ≤ R) (hs : 0 < S)
    (hu : S*R^16 ≤ Z / shortThreshold X Z) : S^3*R^2*X ≤ Z^2 := by
  have ht := cubeThreshold_pos hx hz
  have hh : S*R^16*cubeThreshold X Z ≤ Z :=
    (mul_le_mul_of_nonneg_left (le_max_right (X^(3/5:ℝ)) _) (by positivity :
      0 ≤ S*R^16)).trans ((le_div_iff₀ (ht.trans_le (le_max_right _ _))).mp hu)
  apply le_of_mul_le_mul_right _ hz
  calc
    _ ≤ S^3*R^48*X*Z := by gcongr; norm_num
    _ = (S*R^16*cubeThreshold X Z)^3 := by
      rw [mul_pow,cube_threshold_pow hx hz]; ring
    _ ≤ Z^3 := by gcongr
    _ = _ := by ring

theorem three_fifths_saving (hr : 1 ≤ R) (hs : 0 < S) (hx : 0 < X)
    (hu : S*R^16 ≤ Z / shortThreshold X Z) : S*R^2*X^(3/5:ℝ) ≤ Z := by
  have ht : 0 < X^(3/5:ℝ) := by positivity
  apply le_trans _ ((le_div_iff₀ (ht.trans_le (le_max_left _ _))).mp hu)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) hs.le)
    (le_max_left _ _) ht.le (by positivity)

/-- The three summands correspond, in order, to the two upper cutoffs and
the large conductor or large complementary divisor condition. -/
theorem hybrid_saving (hx : 0 < X) (hz : 0 < Z) (hr : 1 ≤ R) (hs : 1 ≤ S)
    (he : 1 ≤ E) (hd : E ≤ Δ) (hu : S*R^16 ≤ Z / shortThreshold X Z)
    (hl : R^2 ≤ S ∨ R^8 ≤ Δ) :
    hybridTarget X Z (S^2*E)*R ≤ 3 * (Z*Δ*√(S*E)) := by
  have h₁ := zero_lt_one.trans_le hs
  have h₂ := zero_lt_one.trans_le he
  have h₃ := h₂.trans_le hd
  have h₄ := zero_lt_one.trans_le hr
  have hΔ : 1 ≤ Δ^2 := one_le_pow₀ (he.trans hd)
  have he' : E ≤ Δ^2 := hd.trans (le_self_pow₀ (he.trans hd) (by decide))
  have a : S^2*E*√X*R ≤ Z*Δ*√(S*E) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hx.le,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    calc
      _ = S^3*R^2*X * E * (S*E) := by ring
      _ ≤ _ := by have := cube_saving hx hz hr h₁ hu; rw [mul_pow Z Δ]; gcongr
  have b : √(S^2*E)*X^(4/5:ℝ)*√(Z/X)*R ≤ Z*Δ*√(S*E) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hxe : (X^(4/5:ℝ))^2 = X^(3/5:ℝ)*X := by
      rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_add_one hx.ne']; norm_num
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      hxe,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    calc
      _ = S*R^2*X^(3/5:ℝ) * Z * 1 * (S*E) := by field_simp
      _ ≤ Z * Z * Δ^2 * (S*E) := by have := three_fifths_saving hr h₁ hx hu; gcongr
      _ = _ := by ring
  have d : Z*R ≤ Z*Δ*√(S*E) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hz.le
    have hu' : 1 ≤ S*E := one_le_mul_of_one_le_of_one_le hs he
    rcases hl with h | h
    · exact (Real.le_sqrt_of_sq_le (h.trans (le_mul_of_one_le_right h₁.le he))).trans
        (le_mul_of_one_le_left (Real.sqrt_nonneg _) (he.trans hd))
    · exact ((le_self_pow₀ hr (by decide : (8:ℕ) ≠ 0)).trans h).trans
        (le_mul_of_one_le_right h₃.le (Real.one_le_sqrt.mpr hu'))
  unfold hybridTarget
  linarith only [a,b,d]


theorem short_price (hx : 0 < X) (hz : 0 < Z) (hr : 1 ≤ R) (hs : 1 ≤ S)
    (he : 1 ≤ E) (hd : E ≤ Δ) (hu : S*R^16 ≤ Z / shortThreshold X Z)
    (hl : R^2 ≤ S ∨ R^8 ≤ Δ) (hk : 0 < K) (ht : 0 < T) (hw : 0 ≤ x) :
    K^2/(S*T) * (K * (K/E * (K * (K^180 * hybridTarget X Z (S^2*E) *
      (x * pointBound K S E))))) ≤ x * (1/T) * (3*K^187*Z*Δ/R) := by
  have h₁ := zero_lt_one.trans_le hs
  have h₂ := zero_lt_one.trans_le he
  have h₃ := zero_lt_one.trans_le hr
  have hh := (le_div_iff₀ h₃).mpr (hybrid_saving hx hz hr hs he hd hu hl)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ K^180)) (by unfold pointBound; positivity : 0 ≤ x*pointBound K S E))
      hk.le) (by positivity : 0 ≤ K/E)) hk.le) (by positivity : 0 ≤ K^2/(S*T))).trans_eq ?_
  unfold pointBound
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by positivity)]
  ring

end Height

end
end PrimeVariance
