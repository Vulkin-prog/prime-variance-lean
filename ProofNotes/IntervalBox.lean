module

public import ProofNotes.IntervalCosts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted bound at a fixed frequency scale for every product -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.IntervalPair
@[expose] public section

open Mixed Vaughan Sift Height
open scoped Moebius SchwartzMap FourierTransform
variable {ι κ : Type*} {F : Finset ι} {G₀ : Finset κ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V W₀ E Δ z x y u v δ ε θ ν : ℝ}
variable {q a d e i j k l m n p r t₀ u₀ h₀ J : ℕ} {s I : Finset ℕ}
variable {f b : ℕ → ℂ} {F₀ : ℝ → ℂ} {Φ W : 𝓢(ℝ,ℂ)} {c σ : Sign}
variable {ω : ι → ℕ → ℂ} {w : ι → ℝ} {a₁ a₂ a₃ : ι → ℂ}
variable {G₁ G₂ G₃ : List Factor} {p₁ p₂ p₃ : Factor}
variable {A₀ B₀ C₀ : ArithmeticFunction ℝ}

section
variable (h : HeightCost F ω D H T K J V W₀ E)
include h

theorem HeightCost.three_products (hg : ProductBox (G₁++(G₂++G₃)) H T K)
    (hs : Fits (H^5) V W₀ (volume G₁) (volume G₂) (volume G₃)) :
    FourthDual (heights J ×ˢ F) (atPoly T ω (G₁++(G₂++G₃))) (K^291*(H^5)^4*W₀*E^3) := by
  rcases hs with ⟨hl,hu⟩|hs
  · exact h.two_products hg (h.fourth_cost hg.left hl) (by rwa [volume_append])
  have hab : ProductBox (G₁++G₂) H T K :=
    ProductBox.left (G₂:=G₃) (by rw [List.append_assoc]; exact hg)
  have hac : ProductBox (G₁++G₃) H T K :=
    ProductBox.left (G₂:=G₂) (by
      rw [List.append_assoc]
      exact hg.perm ((List.Perm.refl _).append List.perm_append_comm))
  have hv := hg.vol
  have hp := hg.pos
  simp only [volume_append] at hv hp
  have he := pow_le_pow_left₀ hp.le hv 2
  refine (three_tests ?_ (h.max_cost hab) (h.max_cost hac) (h.max_cost hg.right)).mono
    (h.combined (le_trans (sq_nonneg _) (le_max_left _ _))
      (le_trans (sq_nonneg _) (le_max_left _ _)) (le_trans (sq_nonneg _) (le_max_left _ _))
      (by linarith only [he]) hs _ (by decide))
  intro r _
  unfold atPoly
  have hr := h.fam.sieve.film_mul r
  rw [hg.multiply h.range h.fam.budget hr, hab.multiply h.range h.fam.budget hr,
    hac.multiply h.range h.fam.budget hr,hg.right.multiply h.range h.fam.budget hr]
  simp only [norm_mul]
  ring

theorem HeightCost.long_box (hg : ProductBox (p₁::G₁) H T K) (hp : V < p₁.scale) :
    FourthDual (heights J ×ˢ F) (atPoly T ω (p₁::G₁)) (K^291*(H^5)^4*W₀*E^3) := by
  have hv := zero_lt_one.trans_le h.cap.pos
  have hh : H ≤ V := by
    by_contra! hc
    exact (not_lt.mpr h.cap.cube) ((pow_lt_pow_left₀ hc hv.le (by decide : (3:ℕ) ≠ 0)).trans_le
      (pow_le_pow_right₀ h.range.one (by decide)))
  have ht := hg.vol.trans h.cap.cube
  rw [volume_cons] at ht
  have hu : volume G₁ ≤ V^2 := by
    apply le_of_mul_le_mul_left _ hv
    refine le_trans (mul_le_mul_of_nonneg_right hp.le hg.tail.pos.le) ?_
    exact ht.trans_eq (by ring)
  exact h.two_products (G₁:=[p₁]) (G₂:=G₁) hg (h.long_cost hg.head (hh.trans_lt hp)) hu

/-- Dual form of the four-thirds moment bound, uniform over the product boxes. -/
theorem HeightCost.weighted (hg : ProductBox G₁ H T K) :
    FourthDual (heights J ×ˢ F) (atPoly T ω G₁) (K^291*(H^5)^4*W₀*E^3) := by
  by_cases ha : ∀ p ∈ G₁, p.scale ≤ V
  · obtain ⟨a,b,c,hp,hs⟩ := regroup_box h.cap hg ha
    unfold atPoly
    rw [product_perm hp]
    exact h.three_products (hg.perm hp) hs
  push Not at ha
  obtain ⟨p,hp,hu⟩ := ha
  have hperm := List.perm_cons_erase hp
  unfold atPoly
  rw [product_perm hperm]
  exact h.long_box (hg.perm hperm) hu
end

end
end PrimeVariance.IntervalPair
