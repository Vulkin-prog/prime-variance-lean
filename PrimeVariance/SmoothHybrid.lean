module

public import PrimeVariance.DualMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A smooth hybrid fourth moment by Poisson summation -/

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


open Vaughan

theorem Profile.bounded (hf : Profile φ K) (hn : 0 < N) : Bounded (evaluation φ N) (pieces N) K := by
  intro i hi
  obtain ⟨_,hu,hl⟩ := (pieces_mem hn).mp hi
  exact hf.basic.size _ ⟨(le_div_iff₀ hn).mpr (by linarith),(div_le_iff₀ hn).mpr hu⟩

theorem short_fourth [NeZero q] (hb : Budget B K) (hj : 0 < J)
    (hf : Profile φ K) (hn : 0 < N) (hN : (2*N)^2 ≤ B) (hl : N^2 ≤ (J:ℝ)*q) :
    ∑ r ∈ heights J ×ˢ primitive q, ‖polynomial φ N r.1 r.2‖^4 ≤ K^27*((J:ℝ)*q*N^2) := by
  have hk := hb.pos
  have hh := (local_single q).fourth hb hj (by positivity) hN (pieces_within N) (evaluation φ N)
  have he := (hf.bounded hn).mass.trans
    (mul_le_mul_of_nonneg_right (card_within (pieces_within N) (by positivity)) (sq_nonneg K))
  refine hh.trans ?_
  calc
    _ ≤ K^6*(5*((J:ℝ)*q))*(2*N*K^2)^2 := by
      have := mass_nonneg (pieces N) (evaluation φ N)
      gcongr
      linarith
    _ = 20 * (K^10*((J:ℝ)*q*N^2)) := by ring
    _ ≤ _ := hb.inflate_mul (by norm_num) (by decide) (by positivity)

theorem Narrow.long_fourth [NeZero q] (hnw : Narrow φ) (hb : Budget B K)
    (hj : 0 < J) (hq : q ≠ 1) (hf : Profile φ K) (hn : 1 ≤ N)
    (hl : (J:ℝ)*q ≤ N^2) (hu : (8*(J:ℝ)*q^2)^2 ≤ B) :
    ∑ r ∈ heights J ×ˢ primitive q, ‖polynomial φ N r.1 r.2‖^4 ≤ K^27*((J:ℝ)*q*N^2) := by
  have hn' := zero_lt_one.trans_le hn
  have hq' := NeZero.pos q
  have hk := hb.pos
  have hz : |N/(q:ℝ)| = N/q := abs_of_pos (by positivity)
  have h₁ := hnw.dual_mean hb hj hf hn hz hl hu
  let v (r : ℤ × DC q) := r.2⁻¹ (-1) * dualRay φ (-(N/q)) r
  have h₂ : ∑ r ∈ heights J ×ˢ primitive q, ‖v r‖^4 ≤ K^25 * dualMass N q J := by
    refine le_trans ?_ (hnw.dual_mean hb hj hf hn ((abs_neg _).trans hz) hl hu)
    refine sum_le_sum fun r _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    unfold v
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((r.2⁻¹).norm_le_one _)
  have hh := (Sift.power_add (dualRay φ (N/q)) v h₁ h₂).trans
    (hb.inflate_mul (j:=27) (by norm_num) (by decide) (dual_nonneg _ _ _))
  have hs := mul_le_mul_of_nonneg_left hh (sq_nonneg (N^2/q))
  rw [mul_left_comm _ (K^27),dual_scale hn',mul_sum] at hs
  refine le_trans (le_of_eq ?_) hs
  exact sum_congr rfl fun r hr => hnw.poisson_rays hn' hq r.1
    (χ:=r.2) (mem_filter.mp (mem_product.mp hr).2).2

/-- Uniform in the relative sizes of the conductor, the height window and the
length. On the long side the effective dual length is of order J q / N. -/
theorem Narrow.hybrid_fourth [NeZero q] (hnw : Narrow φ) (hb : Budget B K)
    (hj : 0 < J) (hq : q ≠ 1) (hf : Profile φ K) (hn : 1 ≤ N)
    (hN : (2*N)^2 ≤ B) (hu : (8*(J:ℝ)*q^2)^2 ≤ B) :
    ∑ r ∈ heights J ×ˢ primitive q, ‖polynomial φ N r.1 r.2‖^4 ≤ K^27*((J:ℝ)*q*N^2) := by
  rcases le_total (N^2) ((J:ℝ)*q) with h|h
  · exact short_fourth hb hj hf (zero_lt_one.trans_le hn) hN h
  · exact hnw.long_fourth hb hj hq hf hn h hu

end Height


end
end PrimeVariance
