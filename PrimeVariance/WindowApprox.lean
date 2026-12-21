module

public import PrimeVariance.WindowedMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform comparison between an interval prefix and the finite Fourier sum -/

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

def restrictedApprox (X T : ℝ) (p l : ℕ) (A : ArithmeticFunction ℝ) (ω : ι → ℕ → ℂ) (i : ι) :=
  ∑ t ∈ heights l, prefixCoeff X p l t * complete T A (film ω (t,i))

theorem approx_eq (X T : ℝ) (p l : ℕ) (A : ArithmeticFunction ℝ) (ω : ι → ℕ → ℂ) (i : ι) :
    restrictedApprox X T p l A ω i =
      ∑ n ∈ initial T, windowed X p l n * (lift A n * ω i n) := by
  simp only [restrictedApprox,complete,film,poly,windowed,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem prefix_within (hs : Prefix X Z p) : Within (Ioc ⌊X⌋₊ p) (2*X) := by
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  exact ⟨by omega,(Nat.cast_le.mpr hu).trans (by linarith [hs.last,hs.upper])⟩

theorem extend_prefix (hs : Prefix X Z p) (ht : 2*X ≤ T) (A : ArithmeticFunction ℝ) (f : ℕ → ℂ) :
    restricted (Ioc ⌊X⌋₊ p) f A =
      ∑ n ∈ initial T, (if n ∈ Ioc ⌊X⌋₊ p then (1:ℂ) else 0) * (lift A n * f n) := by
  have hh : Ioc ⌊X⌋₊ p ⊆ initial T := by
    intro i hi
    have hu := prefix_within hs i hi
    exact (mem_initial (le_trans (by have := hs.pos; positivity) ht) _).mpr ⟨hu.1,hu.2.trans ht⟩
  have he : (initial T).filter (· ∈ Ioc ⌊X⌋₊ p) = Ioc ⌊X⌋₊ p := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => hh hi)
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,he,restricted_eq]

namespace HybridData
variable (h : HybridData F ω D X H T K l)
include h

theorem approx_mean (hs : Prefix X Z p) (hg : ProductBox G₁ H T K) :
    ∑ i ∈ F, ‖restrictedApprox X T p l (product G₁) ω i‖ ≤
      K^147 * intervalTerm H D (Z/X) := by
  let a (t : ℤ) := ‖prefixCoeff X p l t‖ *
    ∑ i ∈ F, ‖complete T (product G₁) (film ω (t,i))‖
  have hk := h.parts.budget.pos
  have he := h.dpos.trans_le (h.term hs.zpos.le)
  calc
    _ ≤ ∑ t ∈ heights l, a t := by
      unfold a
      simp only [mul_sum]
      rw [sum_comm (s:=heights l)]
      refine sum_le_sum fun i _ => ?_
      unfold restrictedApprox
      simpa only [norm_mul] using norm_sum_le (heights l)
        (fun t => prefixCoeff X p l t * complete T (product G₁) (film ω (t,i)))
    _ = ∑ j ∈ range (depth (T^16)), ∑ t ∈ heights l with octave t = j, a t :=
      (sum_fiberwise_of_maps_to (fun _ ht => h.index_lt ht) a).symm
    _ ≤ ∑ _j ∈ range (depth (T^16)), K^145 * intervalTerm H D (Z/X) :=
      sum_le_sum fun j _ => h.octave_sum hs hg j
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right h.parts.budget.depth_card (by positivity)).trans_eq (by ring)

theorem location (hg : ProductBox G₁ H T K) (hn : product G₁ i ≠ 0) (hi : 0 < i)
    (hu : X < 2^30 * volume G₁) : Central X i := by
  have hv := hg.bundle_ok h.parts.range h.parts.budget
  have hl : volume G₁ ≤ i := le_of_not_gt fun h => hn (hv.below i h)
  have he : (i:ℝ) ≤ 2^degree G₁ * volume G₁ := le_of_not_gt fun h => hn (hv.above i h)
  refine ⟨Nat.cast_pos.mpr hi,by linarith [hg.pos],?_⟩
  exact he.trans ((mul_le_mul
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hg.degree_le) (hg.vol.trans h.root.le)
    hg.pos.le (by positivity)).trans_eq (by ring))

theorem small_error (hg : ProductBox G₁ H T K) (hu : X < 2^30 * volume G₁)
    (hs : Prefix X Z p) (r : ι) (hi : i ∈ initial T) :
    ‖(windowed X p l i - (if i ∈ Ioc ⌊X⌋₊ p then 1 else 0)) * (lift (product G₁) i * ω r i)‖ ≤
      4/(l*resolution X^2) * K^30 := by
  have hk := h.parts.budget.pos
  by_cases hn : product G₁ i = 0
  · rw [lift,hn,Complex.ofReal_zero,zero_mul,mul_zero,norm_zero]
    positivity
  obtain ⟨hp,ht⟩ := within_initial T i hi
  have hh := h.location hg hn hp hu
  have he : ‖lift (product G₁) i‖ ≤ K^30 :=
    ((hg.bundle_ok h.parts.range h.parts.budget).bound.lift_bound (within_initial T) i hi).trans
      (pow_le_pow_right₀ h.parts.budget.one hg.degree_le)
  rw [norm_mul,norm_mul]
  exact mul_le_mul (windowed_error hs h.lpos hh)
    ((mul_le_of_le_one_right (norm_nonneg _) (h.family.norm _ _)).trans he)
    (by positivity) (by positivity)

end HybridData

end Height


end
end PrimeVariance
