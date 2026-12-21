module

public import PrimeVariance.WindowApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A hybrid first moment for all integer prefixes of a short interval -/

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

variable {γ : ℝ → ℝ} {β₀ : ℝ}

namespace HybridData
variable (h : HybridData F ω D X H T K l)
include h

theorem error_cost : 2^31*X * (4/(l*resolution X^2)) ≤ K^10 := by
  have hx := h.pos
  have hl := h.lpos
  have hk := h.parts.budget.pos
  have he : X^3 ≤ (l:ℝ) :=
    (pow_le_pow_right₀ h.base (by decide : 3 ≤ 10)).trans
      ((pow_le_pow_left₀ hx.le (by linarith : X ≤ 2*X) _).trans h.lower)
  have hc : (2:ℝ)^113 ≤ K^10 :=
    le_trans (by norm_num : (2:ℝ)^113 ≤ 4096^10)
      (pow_le_pow_left₀ (by norm_num) h.parts.budget.large _)
  rw [show 2^31*X * (4/(l*resolution X^2)) = 2^113 * (X^3/l) by
    unfold resolution
    field_simp
    ring]
  exact (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr he)).trans hc

theorem row_error (hg : ProductBox G₁ H T K) (hu : X < 2^30 * volume G₁)
    (hs : Prefix X Z p) (r : ι) :
    ‖restrictedApprox X T p l (product G₁) ω r - restricted (Ioc ⌊X⌋₊ p) (ω r) (product G₁)‖ ≤
      K^40 := by
  have hk := h.parts.budget.pos
  have hx := h.pos
  let f (i : ℕ) := (windowed X p l i - (if i ∈ Ioc ⌊X⌋₊ p then 1 else 0)) *
    (lift (product G₁) i * ω r i)
  have ht : 2*X ≤ T := h.root.symm.le.trans h.parts.range.within
  have hs' : initial (packedLength G₁) ⊆ initial T := by
    intro i hi
    have hh := within_initial _ _ hi
    exact (mem_initial (zero_le_one.trans h.parts.range.oneT) _).mpr
      ⟨hh.1,hh.2.trans (hg.limit h.parts.range)⟩
  have hv := hg.pos
  have hp : 0 ≤ packedLength G₁ := by unfold packedLength; positivity
  have hw : (∑ i ∈ initial T, f i) = ∑ i ∈ initial (packedLength G₁), f i := by
    refine (sum_subset hs' ?_).symm
    intro i hi hh
    have hl : packedLength G₁ < i := lt_of_not_ge
      fun h => hh ((mem_initial hp _).mpr ⟨(within_initial _ _ hi).1,h⟩)
    have hz : product G₁ i = 0 := (hg.bundle_ok h.parts.range h.parts.budget).above i hl
    simp [f,lift,hz]
  have hc : ((initial (packedLength G₁)).card:ℝ) ≤ 2^31*X := by
    refine (card_within (within_initial _) hp).trans ?_
    exact (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hg.degree_le)
      (hg.vol.trans h.root.le) hv.le (by positivity)).trans_eq (by ring)
  rw [approx_eq,extend_prefix hs ht,← sum_sub_distrib]
  simp only [← sub_mul]
  change ‖∑ i ∈ initial T, f i‖ ≤ K^40
  rw [hw]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun _ hi => h.small_error hg hu hs r (hs' hi))).trans ?_)
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans h.error_cost)
    (by positivity)).trans_eq (by ring)

theorem prefix_box (hs : Prefix X Z p) (hg : ProductBox G₁ H T K) :
    firstSum (Ioc ⌊X⌋₊ p) F ω (product G₁) ≤ K^148 * intervalTerm H D (Z/X) := by
  have hb := h.parts.budget
  have hk := hb.pos
  have hd := h.dpos
  have he := h.term hs.zpos.le
  have hh := hd.trans_le he
  rcases le_or_gt (2^30*volume G₁) X with hu|hu
  · have hz (i : ℕ) (hi : i ∈ Ioc ⌊X⌋₊ p) : product G₁ i = 0 := by
      have hl := (Nat.floor_lt h.pos.le).mp (mem_Ioc.mp hi).1
      exact (hg.bundle_ok h.parts.range hb).above i (lt_of_le_of_lt
        ((mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hg.degree_le) hg.pos.le).trans hu) hl)
    rw [first_zero hz]
    positivity
  calc
    _ ≤ ∑ i ∈ F, (‖restrictedApprox X T p l (product G₁) ω i‖ + K^40) := by
      refine sum_le_sum fun i _ => ?_
      exact (norm_le_norm_add_norm_sub' _ _).trans
        (add_le_add_right ((norm_sub_rev _ _).le.trans (h.row_error hg hu hs i)) _)
    _ ≤ K^147*intervalTerm H D (Z/X) + 4*D*K^40 := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add (h.approx_mean hs hg)
        (mul_le_mul_of_nonneg_right h.family.size (by positivity))
    _ ≤ K^147*intervalTerm H D (Z/X) + 4*intervalTerm H D (Z/X)*K^147 := by
      gcongr
      exact hb.one
      decide
    _ = 5 * (K^147 * intervalTerm H D (Z/X)) := by ring
    _ ≤ _ := hb.inflate_mul (by norm_num) (by decide) hh.le

theorem prefix_prime (hs : Prefix X Z p) :
    firstSum (Ioc ⌊X⌋₊ p) F ω Λ ≤ K^179 * intervalTerm H D (Z/X) := by
  have hk := h.parts.budget.pos
  have hd := h.dpos.trans_le (h.term hs.zpos.le)
  have hu : Within (Ioc ⌊X⌋₊ p) (H^5) := by rw [h.root]; exact prefix_within hs
  exact (expand_vonMangoldt h.parts hu (by positivity) (fun _ => h.prefix_box hs)).trans_eq
    (by ring)

end HybridData

end Height


end
end PrimeVariance
