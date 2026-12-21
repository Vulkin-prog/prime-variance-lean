module

public import PrimeVariance.WindowScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hybrid estimates for complete convolution products -/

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


structure AtHeight (F : Finset ι) (ω : ι → ℕ → ℂ) (D H T K : ℝ) (J : ℕ) : Prop where
  range : WindowRange H T
  fam : FamilyBounds F ω D (T^16) K
  height : 0 < J
  room : (32*(J:ℝ)*D^2)^2 ≤ T^16

def packedLength (G : List Factor) := (2:ℝ)^degree G * volume G

theorem packed_limit (hx : WindowRange H T) (hk : Budget (T^16) K)
    (h : ProductBox G₁ H T K) :
    packedLength G₁ ≤ K^3 * volume G₁ ∧
    mass (initial (packedLength G₁)) (lift (product G₁)) ≤ K^63 * volume G₁ := by
  have hp := hk.pos
  have hv := h.pos
  have hl : 0 < packedLength G₁ := by unfold packedLength; positivity
  have hc : (2:ℝ)^degree G₁ ≤ K^3 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.degree_le).trans
      ((by norm_num : (2:ℝ)^30 ≤ 4096^3).trans (pow_le_pow_left₀ (by norm_num) hk.large _))
  have he := mul_le_mul_of_nonneg_right hc hv.le
  refine ⟨he,?_⟩
  have ht : Within (initial (packedLength G₁)) T := fun i hi =>
    ⟨(within_initial _ _ hi).1,(within_initial _ _ hi).2.trans (h.limit hx)⟩
  have hu : Bounded (lift (product G₁)) (initial (packedLength G₁)) (K^30) := by
    intro i hi
    exact ((h.bundle_ok hx hk).bound.lift_bound ht i hi).trans
      (pow_le_pow_right₀ hk.one h.degree_le)
  exact hu.mass.trans ((mul_le_mul_of_nonneg_right
    ((card_within (within_initial _) hl.le).trans he) (sq_nonneg _)).trans_eq (by ring))

namespace AtHeight
variable (h : AtHeight F ω D H T K J)
include h

theorem positive : 0 < D := zero_lt_one.trans_le h.fam.sieve.one
theorem level : (1:ℝ) ≤ J*D :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast h.height) h.fam.sieve.one

theorem count : ((heights J ×ˢ F).card:ℝ) ≤ 12*((J:ℝ)*D) := by
  rw [card_product,Nat.cast_mul]
  exact (mul_le_mul (heights_card h.height) h.fam.size (by positivity) (by positivity)).trans_eq
    (by ring)

theorem second (hg : ProductBox G₁ H T K) :
    ∑ r ∈ heights J ×ˢ F, ‖complete T (product G₁) (film ω r)‖^2 ≤
      K^72 * (((J:ℝ)*D+volume G₁)*volume G₁) := by
  have hb := h.fam.budget
  have hd := h.positive
  have hk := hb.pos
  have hv := hg.pos
  have hm : 0 < packedLength G₁ := by unfold packedLength; positivity
  have hu : packedLength G₁ ≤ T := hg.limit h.range
  have hc : Short (product G₁) (packedLength G₁) := (hg.bundle_ok h.range hb).above
  obtain ⟨hl,hh⟩ := packed_limit h.range hb hg
  have he : (J:ℝ)*D+packedLength G₁ ≤ K^3*((J:ℝ)*D+volume G₁) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb.one)) hl
  simp_rw [complete_at hc hm.le hu]
  refine (h.fam.sieve.second hb h.height hm.le
    (hu.trans (le_self_pow₀ h.range.oneT (by decide))) (within_initial _) _).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hh (mass_nonneg _ _)
    (by positivity)).trans ?_
  rw [show K^5*(K^3*((J:ℝ)*D+volume G₁))*(K^63*volume G₁) =
    K^71*(((J:ℝ)*D+volume G₁)*volume G₁) by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb.one (by decide)) (by positivity)

theorem fourth (hg : ProductBox G₁ H T K) :
    ∑ r ∈ heights J ×ˢ F, ‖complete T (product G₁) (film ω r)‖^4 ≤
      K^144 * (((J:ℝ)*D+volume G₁^2)*volume G₁^2) := by
  have hb := h.fam.budget
  have hd := h.positive
  have hk := hb.pos
  have hv := hg.pos
  have hm : 0 < packedLength G₁ := by unfold packedLength; positivity
  have hu : packedLength G₁ ≤ T := hg.limit h.range
  have hc : Short (product G₁) (packedLength G₁) := (hg.bundle_ok h.range hb).above
  obtain ⟨hl,hh⟩ := packed_limit h.range hb hg
  have he : (J:ℝ)*D+packedLength G₁^2 ≤ K^6*((J:ℝ)*D+volume G₁^2) := by
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb.one))
      ((pow_le_pow_left₀ hm.le hl 2).trans_eq (by ring))
  simp_rw [complete_at hc hm.le hu]
  have hu' := (pow_le_pow_left₀ hm.le hu 2).trans
    (pow_le_pow_right₀ h.range.oneT (by decide : 2 ≤ 16))
  refine (h.fam.sieve.fourth hb h.height hm.le hu' (within_initial _) _).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
    (pow_le_pow_left₀ (mass_nonneg _ _) hh 2) (sq_nonneg _) (by positivity)).trans ?_
  rw [show K^6*(K^6*((J:ℝ)*D+volume G₁^2))*(K^63*volume G₁)^2 =
    K^138*(((J:ℝ)*D+volume G₁^2)*volume G₁^2) by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb.one (by decide)) (by positivity)

end AtHeight

end Height


end
end PrimeVariance
