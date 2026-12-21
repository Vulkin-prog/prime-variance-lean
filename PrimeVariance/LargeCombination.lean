module

public import PrimeVariance.LargeBands
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairing the two orientations of the shift -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Sift

open Mixed Exc
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}
variable {v₁ τ ρ ν ℓ₀ α : ℝ} {Λ₀ : ℕ → ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {κ : Type*} {G₀ : Finset κ}

open Vaughan
variable {C₀ D₀ : ArithmeticFunction ℝ}
variable {N₀ u₀ t₀ s₀ h₀ l₀ : ℕ} {U₀ : Finset ℕ} {Q : ℝ} {F₀ : ℝ → ℂ}
variable {z₀ z₁ z₂ : ∀ i : ℕ, DC (i*a) → ℂ}

open Translate

namespace Setup
variable (ob : Setup X P₀ P Q A K W₀ I b F₀ Φ)
include ob

theorem common_window (hd : 0 < d) (hr : 0 < r) (hq : Q ≤ (d:ℝ)*r) (c : Sign)
    (e u a i t : ℕ) :
    amount r e u a X ⌊2*X⌋₊ (sample F₀ 0 X) b Φ c i t =
      Mixed.term r e u a (shiftsBox (stepLength X Q d)) c (Icc 1 ⌊2*X⌋₊)
        (mangoldtWeight (sample F₀ 0 X)) (translate Φ 0 X) b i t := by
  unfold amount Mixed.term cells
  congr 1
  refine sum_congr rfl fun n hn => congrArg (mangoldtWeight (sample F₀ 0 X) n * ·) ?_
  have hX := ob.regime.Xpos
  have hh := ob.regime.step_one hd
  have h₁ := box_covers ob.stage.one (show (0:ℝ) < r by positivity) Nat.one_pos hr
    (by simp) ob.stage.cutoff hn c
  simp only [stepLength,Nat.cast_one,mul_one,mul_div_assoc] at h₁
  have h₂ := box_covers ob.stage.one ob.regime.start hd hr hq ob.stage.cutoff hn c
  refine sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
  · intro k hk he
    exact mul_eq_zero_of_left (Classical.byContradiction fun h => he
      (h₂ k ((box_mem (by positivity)).mp hk).1 h)) _
  intro k hk he
  exact mul_eq_zero_of_left (Classical.byContradiction fun h => he
    (h₁ k ((box_mem (by positivity)).mp hk).1 h)) _

theorem large_band (hd : 0 < d) (hdQ : (d:ℝ) ≤ 2*Q) (he : e ∈ d.divisors)
    (hs : Band s S a e) (hS : S ≤ P) (hQ : Q ≤ K^480*S^2) (hu' : 0 < u₀)
    (hu : Within U₀ (factorLength Q d)) (hq : ∀ r ∈ U₀, Q ≤ (d:ℝ)*r) (c : Sign) :
    (∑ r ∈ U₀, ‖subtotal r e u₀ a X P ⌊2*X⌋₊ I (sample F₀ 0 X) b Φ c s‖) ≤
      K^12*(2*X)*√e * penalty K W₀ U₀ := by
  let G := fun (p : Sign) (r : ℕ) => ∑ i ∈ s, ∑ t ∈ partners (slice I e u₀) P i,
      Mixed.term r e u₀ a (Exc.side p (stepLength X Q d)) c
        (Icc 1 ⌊2*X⌋₊) (mangoldtWeight (sample F₀ 0 X)) (translate Φ 0 X) b i t
  have hK := ob.stage.control.pos
  have hX := ob.regime.Xpos
  have hp := penalty_nonneg K W₀ U₀
  refine le_trans (b := ∑ r ∈ U₀, (‖G .even r‖ + ‖G .odd r‖)) ?_ ?_
  · refine sum_le_sum fun r hr => le_trans ?_ (norm_add_le _ _)
    have h := ob.common_window hd (hu _ hr).1 (hq _ hr) c
    simp only [subtotal,h,G,Mixed.term,cells,shiftsBox,sum_union (sides_disjoint _),
      mul_add,sum_add_distrib,le_refl]
  rw [sum_add_distrib]
  refine (add_le_add (ob.band_side hd hdQ he hs hS hQ hu' hu c .even)
    (ob.band_side hd hdQ he hs hS hQ hu' hu c .odd)).trans ?_
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right (by linarith [ob.large] : 2 ≤ K)
    (by positivity)).trans_eq (by ring)

end Setup

end Sift


end
end PrimeVariance
