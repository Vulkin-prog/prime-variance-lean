module

public import PrimeVariance.HybridGrid
public import PrimeVariance.Bisection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The discrete hybrid sieve for arbitrary coefficients and their products -/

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

structure Budget (B K : ℝ) : Prop where
  control : Bounds B K
  large : 4096 ≤ K
  grid : hybridConstant ≤ K

namespace Budget
variable (h : Budget B K)
include h

theorem pos : 0 < K := h.control.pos

theorem depth_max : (depth B:ℝ)+1 ≤ K^2 :=
  depth_le h.control.scale (by linarith [h.large]) h.control.log

theorem depth_card : ((range (depth B)).card:ℝ) ≤ K^2 := by
  rw [card_range]
  linarith only [h.depth_max]
end Budget

theorem dyad_point (hs : Within s M) (j : ℕ) (i : ℕ) (hi : i ∈ dyad s j) :
    0 ≤ point (Real.log (2^j)) i ∧ point (Real.log (2^j)) i < 1 := by
  obtain ⟨hi',hl,hu⟩ := dyad_range hs j i hi
  have hh := Real.log_le_log (by positivity) hl
  have hh' := Real.log_le_log (by positivity) hu
  rw [Real.log_mul (by positivity) (by positivity)] at hh'
  unfold point
  constructor <;> linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

namespace LocalSieve
variable (hs : LocalSieve F ω D) (hb : Budget B K)
include hs hb

theorem second (hj : 0 < J) (hm : 0 ≤ M) (hu : M ≤ B) (ht : Within s M) (z : ℕ → ℂ) :
    ∑ r ∈ heights J ×ˢ F, ‖poly s z (film ω r)‖^2 ≤
      K^5*(J*D+M)*mass s z := by
  have hd := hs.one
  have hk := hb.pos
  have hz := mass_nonneg s z
  have hw : Within s B := fun i hi => ⟨(ht i hi).1,(ht i hi).2.trans hu⟩
  have he (r : ℤ × ι) : poly s z (film ω r) =
      ∑ j ∈ range (depth B), poly (dyad s j) z (film ω r) :=
    (sum_fiberwise_of_maps_to (fun i hi => depth_index hw hi)
      (fun i => z i * film ω r i)).symm
  have hp (j : ℕ) (_ : j ∈ range (depth B)) :
      ∑ r ∈ heights J ×ˢ F, ‖poly (dyad s j) z (film ω r)‖^2 ≤ K*(J*D+M)*mass s z := by
    refine (hs.hybrid hj hm (dyad_within ht j) (dyad_point ht j) z).trans ?_
    have hl := hybridConstant_pos
    exact mul_le_mul (mul_le_mul_of_nonneg_right hb.grid (by positivity))
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
      (mass_nonneg _ _) (by positivity)
  simp_rw [he]
  exact (Exc.sum_sq_const (by positivity) hb.depth_card hp).trans_eq (by ring)

theorem fourth (hj : 0 < J) (hm : 0 ≤ M) (hu : M^2 ≤ B) (ht : Within s M) (z : ℕ → ℂ) :
    ∑ r ∈ heights J ×ˢ F, ‖poly s z (film ω r)‖^4 ≤
      K^6*(J*D+M^2)*(mass s z)^2 := by
  have hk := hb.pos
  have hd := hs.one
  rw [sq] at hu
  have hh := hs.second hb hj (mul_nonneg hm hm) hu (Product.within_mul ht ht)
    (Product.coeff s s z z)
  have he (r : ℤ × ι) : ‖poly s z (film ω r)‖^4 =
      ‖poly (Product.support s s) (Product.coeff s s z z) (film ω r)‖^2 := by
    rw [← Product.eval s s z z _ (hs.film_mul r),norm_mul]
    ring
  simp_rw [he]
  exact hh.trans ((mul_le_mul_of_nonneg_left
    (Product.mass_coeff ht ht z z K (fun _ hp hi => hb.control.small hp (hi.trans hu)))
    (by positivity)).trans_eq (by ring))

end LocalSieve

end Height


end
end PrimeVariance
