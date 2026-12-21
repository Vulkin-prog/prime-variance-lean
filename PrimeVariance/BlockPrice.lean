module

public import PrimeVariance.LayerFourth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two frequency regimes at and beyond the stationary range -/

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


theorem height_le (ht : t₀ ∈ heights J) : |(t₀:ℝ) / 128| ≤ J := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp ht
  have hn : -(J:ℝ) ≤ t₀ := by exact_mod_cast hl
  have hp : (t₀:ℝ) ≤ J := by exact_mod_cast hu
  rw [abs_le]
  constructor <;> linarith

theorem block_price (hk : 4096 ≤ K) (hj : 1 ≤ H) (hd : 0 < D)
    (hy : 0 < Y) (he : (M*H)^2 ≤ Y^2*D) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ t : ℝ, |t| ≤ H → Price t K Y R) ∧
      R^4*Y^2 * (D+(2*M)^2) ≤ K^8 * (65*D) := by
  have hk' : 0 < K := by linarith
  have h₀ : 0 < H := by linarith
  have h₁ : 512*K ≤ K^2 := by nlinarith
  by_cases hh : 4*H ≤ Y
  · have hs : 1 ≤ Y^2 := by nlinarith
    rw [mul_pow] at he
    have hu : M^2 ≤ Y^2*D := (le_mul_of_one_le_right (sq_nonneg M) (one_le_pow₀ hj (n:=2))).trans he
    have hv : D+(2*M)^2 ≤ Y^2*(65*D) := by nlinarith [le_mul_of_one_le_left hd.le hs]
    refine ⟨K^2/Y,by positivity,fun t ht => Or.inr ⟨by linarith, by gcongr⟩,?_⟩
    exact (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ (K^2/Y)^4*Y^2)).trans_eq
      (by field_simp)
  · have hh' : M^2 ≤ 16*D := by
      apply le_of_mul_le_mul_right _ (show 0 < H^2 by positivity)
      rw [← mul_pow]
      exact he.trans ((mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hy.le (not_le.mp hh).le 2) hd.le).trans_eq (by ring))
    refine ⟨K^2/√Y,by positivity,fun t _ => Or.inl (by gcongr; nlinarith),?_⟩
    have hw : (K^2/√Y)^4 * Y^2 = K^8 := by
      rw [div_pow,show (√Y)^4 = Y^2 from by
        rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hy.le]]
      field_simp
    rw [hw]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

theorem block_gain {Q : ℝ} (hk : 4096 ≤ K) (hj : 1 ≤ H) (hq : 0 < Q)
    (hn : 0 < N) (hm : 0 < M) (hl : H*Q ≤ N^2) :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ t : ℝ, |t| ≤ H → Price t K (N/Q*M) R) ∧
      (N^2/Q)^2 * ((3*R)^4 * (K^6*(H*Q+(2*M)^2)*(2*M)^2)) ≤ K^16*(H*Q*N^2) := by
  have hh : 0 < H := by linarith
  have hk' : 0 < K := by linarith
  have he : (M*H)^2 ≤ (N/Q*M)^2*(H*Q) := by
    calc
      _ = (M^2*H/Q)*(H*Q) := by field_simp
      _ ≤ (M^2*H/Q)*N^2 := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by field_simp
  obtain ⟨R,hr,hp,ha⟩ := block_price hk hj (mul_pos hh hq) (by positivity) he
  refine ⟨R,hr,hp,?_⟩
  have hb : (21060:ℝ) ≤ K^2 := by nlinarith
  calc
    _ = 324*K^6*N^2 * (R^4*(N/Q*M)^2*(H*Q+(2*M)^2)) := by ring
    _ ≤ 324*K^6*N^2 * (K^8*(65*(H*Q))) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = 21060 * (K^14*(H*Q*N^2)) := by ring
    _ ≤ K^2 * (K^14*(H*Q*N^2)) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by ring

end Height


end
end PrimeVariance
