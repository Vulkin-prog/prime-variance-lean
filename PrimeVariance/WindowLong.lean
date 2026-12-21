module

public import PrimeVariance.WindowMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Complete long factors and the loss from smoothing -/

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

theorem smooth (hg : ProductBox [p₁] H T K) (hp : H < p₁.scale) :
    ∑ r ∈ heights J ×ˢ F, ‖complete T p₁.fn (film ω r)‖^4 ≤
      K^143 * ((J:ℝ)*D*p₁.scale^2) := by
  obtain ⟨φ,N,u,hnw,hf,hn,hN,hu,he⟩ := (hg.good _ (by simp)).large hp
  have hb := h.fam.budget
  have hd := h.positive
  have hk := hb.pos
  have hv := h.range.pos.trans hp
  have hl := zero_lt_one.trans_le hn
  have ht : 2*N ≤ T := by
    have hu' : p₁.scale ≤ H^5 := by simpa [volume] using hg.vol
    exact (show 2*N ≤ 2^2*p₁.scale by linarith).trans (h.range.expand (by decide) hu')
  have hh := h.fam.smooth h.height h.room hnw hf hn
    ((pow_le_pow_left₀ (by positivity) ht 2).trans (pow_le_pow_right₀ h.range.oneT (by decide)))
  simp_rw [complete_window hnw hl ht he,norm_mul,mul_pow]
  rw [← mul_sum]
  calc
    _ ≤ K^4 * (K^28*((J:ℝ)*D*N^2)) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu _) hh
        (sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ ≤ K^4 * (K^28*((J:ℝ)*D*(2*p₁.scale)^2)) := by gcongr
    _ = 4*(K^32*((J:ℝ)*D*p₁.scale^2)) := by ring
    _ ≤ _ := hb.inflate_mul (by norm_num) (by decide) (by positivity)

theorem smooth_second (hg : ProductBox [p₁] H T K) (hp : H < p₁.scale) :
    ∑ r ∈ heights J ×ˢ F, ‖complete T p₁.fn (film ω r)‖^2 ≤
      K^72 * ((J:ℝ)*D*p₁.scale) := by
  have hb := h.fam.budget
  have hd := h.positive
  have hk := hb.pos
  have hv := h.range.pos.trans hp
  have he := sum_mul_sq_le_sq_mul_sq (heights J ×ˢ F) (fun _ => (1:ℝ))
    (fun r => ‖complete T p₁.fn (film ω r)‖^2)
  simp only [one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one,← pow_mul,
    show (2:ℕ)*2 = 4 by decide] at he
  apply le_of_sq_le_sq _ (by positivity)
  refine he.trans ((mul_le_mul h.count (h.smooth hg hp)
    (sum_nonneg fun _ _ => by positivity) (by positivity)).trans ?_)
  rw [show 12*((J:ℝ)*D)*(K^143*((J:ℝ)*D*p₁.scale^2)) =
    12*(K^143*((J:ℝ)*D*p₁.scale)^2) by ring,mul_pow (K^72),← pow_mul]
  exact hb.inflate_mul (by norm_num) (by decide) (sq_nonneg _)

end AtHeight

theorem four_norms {a₄ : ι → ℂ}
    (h₁ : ∑ i ∈ F, ‖a₁ i‖^4 ≤ A) (h₂ : ∑ i ∈ F, ‖a₂ i‖^4 ≤ B)
    (h₃ : ∑ i ∈ F, ‖a₃ i‖^4 ≤ C) (h₄ : ∑ i ∈ F, ‖a₄ i‖^4 ≤ D) :
    (∑ i ∈ F, ‖a₁ i * (a₂ i * (a₃ i * a₄ i))‖)^4 ≤ A * B * (C * D) := by
  have hp (f g : ι → ℂ) {X Y : ℝ} (hf : ∑ i ∈ F, ‖f i‖^4 ≤ X) (hg : ∑ i ∈ F, ‖g i‖^4 ≤ Y) :
      (∑ i ∈ F, (‖f i‖*‖g i‖)^2)^2 ≤ X*Y := by
    have hh := sum_mul_sq_le_sq_mul_sq F (fun i => ‖f i‖^2) (fun i => ‖g i‖^2)
    simp only [← mul_pow,← pow_mul,show (2:ℕ)*2 = 4 by decide] at hh
    exact hh.trans (mul_le_mul hf hg (sum_nonneg fun _ _ => by positivity)
      ((sum_nonneg fun _ _ => by positivity).trans hf))
  simp only [norm_mul,← mul_assoc (‖a₁ _‖) (‖a₂ _‖)]
  have he := sum_mul_sq_le_sq_mul_sq F (fun i => ‖a₁ i‖*‖a₂ i‖) (fun i => ‖a₃ i‖*‖a₄ i‖)
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) he 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul (hp _ _ h₁ h₂) (hp _ _ h₃ h₄) (sq_nonneg _)
    ((sq_nonneg _).trans (hp _ _ h₁ h₂))

end Height


end
end PrimeVariance
