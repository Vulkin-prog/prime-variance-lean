module

public import PrimeVariance.StripBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summation over the partners of a large conductor -/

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
variable {l₀ v₀ p₀ u₀ s₀ N₀ t₁ : ℕ} {k₀ : ℤ} {U₀ : Finset ℤ}

open Exc Translate

namespace Strip
variable (h : Strip X Z Y K R P₀ P A Δ r I b f Φ)
    (bl : Block (2*X) K P₀ P r e u₀ a (stripSet c X Z r) (translate Φ X Z) I b)
include h bl


theorem per_factor (hd : (e:ℝ) ≤ Δ) (hs : Band s S a e) (hu : S ≤ P)
    (ht : t₁ ∈ initial P) (hi : ∀ i ∈ s, u₀*(i*t₁) ∈ I)
    (hl : R^2 ≤ S ∨ R^8 ≤ Δ) :
    ‖∑ i ∈ s, shortAmount r e u₀ a X Z f b Φ c i t₁‖ ≤ (1/t₁) * (15*K^188*Z*Δ/R) := by
  have hh := h.control.pos
  have hx := h.xpos
  have hz := h.zpos
  have hd' := h.dpos
  have hr := h.Rpos
  have : NeZero a := ⟨bl.apos.ne'⟩
  obtain ⟨w,hw,hm,hp⟩ := h.variation.edges h.length h.top hh.le h.samples c
  rcases s.eq_empty_or_nonempty with h₀|⟨i₀,hm₀⟩
  · rw [h₀,sum_empty,norm_zero]; positivity
  have ht' : Squarefree t₁ := (h.support.sqfree _ (hi _ hm₀)).squarefree_of_dvd
    (dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _))
  have hend : (⌊X+Z⌋₊:ℝ) ≤ 2*X := (Nat.floor_le (by positivity)).trans (by linarith [h.top])
  have hs' := squeezed_cutoff hx hz h.top h.cutoff
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ interval X Z,
        shortRow r e u₀ t₁ a j b (edge ⌊X+Z⌋₊ (line c f (squeezed Φ hx hz) X) j) (X/r) X i := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi' => ?_)
      have : NeZero i := hs.pos ⟨i,hi'⟩
      exact short_cost h.length h.top h.rpos h.cutoff
    _ ≤ ∑ j ∈ interval X Z, w j * (1/t₁) * (3*K^187*Z*Δ/R) := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => h.per_edge bl hd hs hu ht ht' hi hl hj (hw j hj)
        (hp j hj) (compact_edge hs' hx hend ?_)
      obtain ⟨hl',hu'⟩ := mem_Ioc.mp hj
      exact mem_Icc.mpr ⟨by omega,hu'⟩
    _ ≤ 5*K * (1/t₁) * (3*K^187*Z*Δ/R) := by rw [← sum_mul,← sum_mul]; gcongr
    _ = _ := by ring

theorem large_band (hd : (e:ℝ) ≤ Δ) (hs : Band s S a e) (hu : S ≤ P)
    (hl : R^2 ≤ S ∨ R^8 ≤ Δ) :
    ‖∑ i ∈ s, ∑ t ∈ partners (slice I e u₀) P i,
      shortAmount r e u₀ a X Z f b Φ c i t‖ ≤ 15*K^189*Z*Δ/R := by
  have hh := h.control.pos
  have hz := h.zpos
  have hd' := h.dpos
  have hr := h.Rpos
  let G := shortAmount r e u₀ a X Z f b Φ c
  let U (t : ℕ) := s.filter fun i => i*t ∈ slice I e u₀
  have he : (∑ i ∈ s, ∑ t ∈ partners (slice I e u₀) P i, G i t) =
      ∑ t ∈ initial P, ∑ i ∈ U t, G i t := by simp only [U,partners,sum_filter]; rw [sum_comm]
  change ‖∑ i ∈ s, ∑ t ∈ partners (slice I e u₀) P i, G i t‖ ≤ _
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ t ∈ initial P, (1/t) * (15*K^188*Z*Δ/R) := by
      refine sum_le_sum fun t ht => ?_
      have hv : Band (U t) S a e := ⟨hs.lower,hs.divides,
        fun i hi => hs.bounds i (mem_filter.mp hi).1,
        fun i hi => hs.conductor i (mem_filter.mp hi).1⟩
      exact h.per_factor bl hd hv hu ht
        (fun i hi => ((mem_slice bl.upos).mp (mem_filter.mp hi).2).2) hl
    _ ≤ K*(15*K^188*Z*Δ/R) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (h.control.harmonic _ (fun n hn => ⟨(within_initial P n hn).1,
          (within_initial P n hn).2.trans h.upper⟩)) (by positivity)
    _ = _ := by ring

end Strip

end Height


end
end PrimeVariance
