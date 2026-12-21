module

public import PrimeVariance.WindowCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The hybrid first moment for each retained product box -/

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


namespace AtHeight
variable (h : AtHeight F ω D H T K J)
include h

theorem pair (hg : ProductBox (G₁++G₂) H T K) (h₁ : volume G₁ ≤ H^3)
    (h₂ : volume G₂ ≤ H^3) :
    ∑ r ∈ heights J ×ˢ F, ‖complete T (product (G₁++G₂)) (film ω r)‖ ≤
      K^72 * boxTerm H (J*D) := by
  have he (r : ℤ × ι) := hg.multiply h.range h.fam.budget (h.fam.sieve.film_mul r)
  have hl := hg.vol
  rw [volume_append] at hl
  simp_rw [he]
  exact pair_estimate h.range.pos.le (zero_le_one.trans h.level) h₁ h₂ hl hg.left.pos.le
    hg.right.pos.le hg.left.pos.le hl (h.second hg.left) (h.second hg.right)

theorem one_long (hg : ProductBox (p₁::G₁) H T K) (hp : H < p₁.scale)
    (hu : volume G₁ ≤ H^3) :
    ∑ r ∈ heights J ×ˢ F, ‖complete T (product (p₁::G₁)) (film ω r)‖ ≤
      K^72 * boxTerm H (J*D) := by
  have he (r : ℤ × ι) := hg.cons h.range h.fam.budget (h.fam.sieve.film_mul r)
  have hh := h.range.pos
  have hl := hg.vol
  rw [volume_cons] at hl
  simp_rw [he]
  have hs := h.smooth_second hg.head hp
  rw [← add_zero ((J:ℝ)*D)] at hs
  exact pair_estimate hh.le (zero_le_one.trans h.level) (by positivity) hu
    (by rw [zero_mul]; positivity) le_rfl hg.tail.pos.le (hh.trans hp).le hl hs (h.second hg.tail)

theorem smooth_fourth (hg : ProductBox [p₁] H T K) (hp : H < p₁.scale) :
    ∑ r ∈ heights J ×ˢ F, ‖complete T p₁.fn (film ω r)‖^4 ≤
      K^144 * ((J:ℝ)*D*p₁.scale^2) := by
  have := h.positive
  exact (h.smooth hg hp).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.fam.budget.one (by decide)) (by positivity))

theorem three_long (hg : ProductBox (p₁::p₂::p₃::G₁) H T K) (h₁ : H < p₁.scale)
    (h₂ : H < p₂.scale) (h₃ : H < p₃.scale) (hu : volume G₁^2 ≤ H) :
    ∑ r ∈ heights J ×ˢ F, ‖complete T (product (p₁::p₂::p₃::G₁)) (film ω r)‖ ≤
      K^144 * boxTerm H (J*D) := by
  have he (r : ℤ × ι) := hg.cons h.range h.fam.budget (h.fam.sieve.film_mul r)
  have hf (r : ℤ × ι) := hg.tail.cons h.range h.fam.budget (h.fam.sieve.film_mul r)
  have hi (r : ℤ × ι) := hg.tail.tail.cons h.range h.fam.budget (h.fam.sieve.film_mul r)
  have hl := hg.vol
  have hn := hg.pos.le
  simp only [volume_cons] at hl hn
  simp_rw [he,hf,hi]
  exact triple_estimate h.range.one (zero_le_one.trans h.level) hl hn hu (h.smooth_fourth hg.head h₁)
    (h.smooth_fourth hg.tail.head h₂) (h.smooth_fourth hg.tail.tail.head h₃)
    (h.fourth hg.tail.tail.tail)

theorem box (hg : ProductBox G₁ H T K) :
    ∑ r ∈ heights J ×ˢ F, ‖complete T (product G₁) (film ω r)‖ ≤
      K^144 * boxTerm H (J*D) := by
  have hh : K^72 * boxTerm H (J*D) ≤ K^144 * boxTerm H (J*D) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.fam.budget.one (by decide))
      (box_nonnegative h.range.pos.le (zero_le_one.trans h.level))
  rcases grouping h.range.one hg.vol hg.valid with ⟨hp,h₁,h₂⟩|⟨hp,hl,hu⟩|⟨hp,h₁,h₂,h₃,hu⟩
  · rw [product_perm hp]
    exact (h.pair (hg.perm hp) h₁ h₂).trans hh
  · rw [product_perm hp]
    exact (h.one_long (hg.perm hp) hl hu).trans hh
  · rw [product_perm hp]
    exact h.three_long (hg.perm hp) h₁ h₂ h₃ hu

end AtHeight

end Height


end
end PrimeVariance
