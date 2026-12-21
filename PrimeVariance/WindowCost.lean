module

public import PrimeVariance.WindowLong
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scale inequalities for the three product estimates -/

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

open Vaughan
open Sift (Factor degree volume product bundle product_cons volume_cons degree_cons volume_one bundle_valid)

variable {p₁ p₂ p₃ p₄ : Factor} {G₁ G₂ G₃ G₄ L₀ L₁ L₂ : List Factor}


def boxTerm (H U : ℝ) := U*√(H^5) + 2*√U*H^4 + H^5

theorem box_nonnegative (hh : 0 ≤ H) (hu : 0 ≤ U) : 0 ≤ boxTerm H U := by
  unfold boxTerm
  positivity

theorem pair_scale (hh : 0 ≤ H) (hu : 0 ≤ U)
    (hx : x ≤ H^3) (hy : y ≤ H^3) (hxy : x*y ≤ H^5) :
    (U+x)*(U+y)*H^5 ≤ (boxTerm H U)^2 := by
  have he : (U+x)*(U+y) ≤ U^2+2*U*H^3+H^5 := by
    nlinarith [mul_le_mul_of_nonneg_left hx hu,mul_le_mul_of_nonneg_left hy hu]
  have hv (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      a^2+b^2+c^2 ≤ (a+b+c)^2 := by
    nlinarith [mul_nonneg ha hb,mul_nonneg ha hc,mul_nonneg hb hc]
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  unfold boxTerm
  refine le_trans ?_ (hv _ _ _ (by positivity) (by positivity) (by positivity))
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hu,Real.sq_sqrt (by positivity)]
  nlinarith only [show 0 ≤ U*H^8 by positivity]

theorem pair_estimate (hh : 0 ≤ H) (hu : 0 ≤ U)
    (hx : x ≤ H^3) (hy : y ≤ H^3) (hxy : x*y ≤ H^5)
    (hx' : 0 ≤ x) (hy' : 0 ≤ y) (hm : 0 ≤ M) (hmn : M*N ≤ H^5)
    (h₁ : ∑ i ∈ F, ‖a₁ i‖^2 ≤ K^72*((U+x)*M))
    (h₂ : ∑ i ∈ F, ‖a₂ i‖^2 ≤ K^72*((U+y)*N)) :
    ∑ i ∈ F, ‖a₁ i * a₂ i‖ ≤ K^72 * boxTerm H U := by
  have := box_nonnegative hh hu
  simp only [norm_mul]
  apply le_of_sq_le_sq _ (by positivity)
  have he := sum_mul_sq_le_sq_mul_sq F (fun i => ‖a₁ i‖) (fun i => ‖a₂ i‖)
  refine he.trans ((mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_)
  rw [show K^72*((U+x)*M)*(K^72*((U+y)*N)) =
    (K^72)^2*((U+x)*(U+y)*(M*N)) by ring,mul_pow (K^72)]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hmn (by positivity)).trans
    (pair_scale hh hu hx hy hxy)) (sq_nonneg _)

theorem triple_scale (hh : 1 ≤ H) (hu : 0 ≤ U) (hm : M^2 ≤ H) :
    U^3*(U+M^2)*(H^5)^2 ≤ (boxTerm H U)^4 := by
  have hp := zero_lt_one.trans_le hh
  have hs : H ≤ √(H^5) := Real.le_sqrt_of_sq_le (pow_le_pow_right₀ hh (by decide))
  have hd : U ≤ U+√(H^5) := le_add_of_nonneg_right (by positivity)
  have he : U+M^2 ≤ U+√(H^5) := by linarith
  calc
    _ ≤ (U+√(H^5))^3*(U+√(H^5))*(H^5)^2 := by gcongr
    _ = ((U+√(H^5))*√(H^5))^4 := by
      rw [mul_pow _ (√(H^5)),show (√(H^5))^4 = (H^5)^2 by
        rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]]
      ring
    _ ≤ _ := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [add_mul,Real.mul_self_sqrt (by positivity),boxTerm]
      gcongr
      exact le_add_of_nonneg_right (by positivity)

theorem triple_estimate {a₄ : ι → ℂ} (hh : 1 ≤ H) (hu : 0 ≤ U)
    (hvol : x*(y*(z*M)) ≤ H^5) (hv : 0 ≤ x*(y*(z*M))) (hm : M^2 ≤ H)
    (h₁ : ∑ i ∈ F, ‖a₁ i‖^4 ≤ K^144*(U*x^2))
    (h₂ : ∑ i ∈ F, ‖a₂ i‖^4 ≤ K^144*(U*y^2))
    (h₃ : ∑ i ∈ F, ‖a₃ i‖^4 ≤ K^144*(U*z^2))
    (h₄ : ∑ i ∈ F, ‖a₄ i‖^4 ≤ K^144*((U+M^2)*M^2)) :
    ∑ i ∈ F, ‖a₁ i * (a₂ i * (a₃ i * a₄ i))‖ ≤ K^144 * boxTerm H U := by
  have := box_nonnegative (zero_le_one.trans hh) hu
  apply (pow_le_pow_iff_left₀ (sum_nonneg fun _ _ => norm_nonneg _)
    (by positivity : 0 ≤ K^144 * boxTerm H U) (by decide : (4:ℕ) ≠ 0)).mp
  refine (four_norms h₁ h₂ h₃ h₄).trans ?_
  calc
    _ = (K^144)^4 * (U^3*(U+M^2)*(x*(y*(z*M)))^2) := by ring
    _ ≤ (K^144)^4 * (U^3*(U+M^2)*(H^5)^2) := by gcongr
    _ ≤ _ := (mul_le_mul_of_nonneg_left (triple_scale hh hu hm) (by positivity)).trans_eq
      (mul_pow _ _ _).symm

end Height


end
end PrimeVariance
