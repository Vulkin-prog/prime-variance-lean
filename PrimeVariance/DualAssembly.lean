module

public import PrimeVariance.DualLayers
public import PrimeVariance.BlockPrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the finite part of the dual series over logarithmic blocks -/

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

def dualMass (N : ℝ) (q J : ℕ) := (J:ℝ)*q^3/N^2

theorem dual_nonneg (N : ℝ) (q J : ℕ) : 0 ≤ dualMass N q J := by
  unfold dualMass
  positivity

theorem dual_scale [NeZero q] (hn : 0 < N) (J : ℕ) :
    (N^2/q)^2 * dualMass N q J = (J:ℝ)*q*N^2 := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  unfold dualMass
  field_simp

theorem dual_block [NeZero q] (hb : Budget B K) (hj : 0 < J)
    (hf : Profile φ K) (hn : 0 < N) (hz : |z| = N/q)
    (hl : (J:ℝ)*q ≤ N^2) (hm : 0 < m)
    (hu : (2*(m:ℝ))^2 ≤ B) (hs : InScale s m) :
    ∑ r ∈ heights J ×ˢ primitive q, ‖∑ i ∈ s, dualTerm φ z r i‖^4 ≤
      K^16 * dualMass N q J := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨R,hr,hp,ha⟩ := block_gain hb.large (H:=J) (M:=m) (by exact_mod_cast hj)
    hq hn (by positivity) hl
  have hh := ray_block (q:=q) hb hj hf hm hr (Y:=N/q*m) (z:=z) (by positivity)
    (by rw [hz]) (fun t ht => hp _ (height_le ht)) hu hs
  refine hh.trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < (N^2/q)^2 by positivity)
  rw [mul_left_comm _ (K^16),dual_scale hn]
  exact ha

theorem dual_finite [NeZero q] (hb : Budget B K) (hj : 0 < J)
    (hf : Profile φ K) (hn : 0 < N) (hz : |z| = N/q)
    (hl : (J:ℝ)*q ≤ N^2) (hu : (2*L)^2 ≤ B) (hs : Within s L) :
    ∑ r ∈ heights J ×ˢ primitive q, ‖∑ i ∈ s, dualTerm φ z r i‖^4 ≤
      K^24 * dualMass N q J := by
  have hk := hb.pos
  have hd := dual_nonneg N q J
  have hs' : Within s B := by
    intro i hi
    have hh := (hs i hi).2
    exact ⟨(hs i hi).1,hh.trans (by nlinarith [hb.control.scale,sq_nonneg (2*L-1)])⟩
  let f (j : ℕ) (r : ℤ × DC q) := ∑ i ∈ dyad s j, dualTerm φ z r i
  have he (r : ℤ × DC q) : ∑ i ∈ s, dualTerm φ z r i = ∑ j ∈ range (depth B), f j r :=
    (sum_fiberwise_of_maps_to (fun i hi => depth_index hs' hi) (dualTerm φ z r)).symm
  have hg (j : ℕ) (_ : j ∈ range (depth B)) :
      ∑ r ∈ heights J ×ˢ primitive q, ‖f j r‖^4 ≤ K^16 * dualMass N q J := by
    by_cases h : (dyad s j).Nonempty
    · have h₁ : InScale (dyad s j) ((2^j:ℕ):ℝ) := by simpa using dyad_range hs j
      have h₂ := h₁.upper (dyad_within hs j) h
      exact dual_block hb hj hf hn hz hl (by positivity) (le_trans (by gcongr) hu) h₁
    · simp only [f,not_nonempty_iff_eq_empty.mp h,sum_empty,norm_zero,zero_pow (by decide : 4 ≠ 0),
        sum_const_zero]
      positivity
  simp_rw [he]
  exact (Sift.power_uniform (by positivity) hb.depth_card hg).trans_eq (by ring)

end Height


end
end PrimeVariance
