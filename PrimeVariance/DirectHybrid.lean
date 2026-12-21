module

public import PrimeVariance.WindowStatement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A direct proof of Lemma 10.1 by the hybrid large sieve -/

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

theorem band_capacity (hx : 2 ≤ X) (hs : 0 ≤ S) (ha : 0 < a) (hu : S*a ≤ X^2) :
    4*(S^2*a) ≤ X^8 := by
  have hh : S ≤ X^2 :=
    (le_mul_of_one_le_right hs (by exact_mod_cast ha : (1:ℝ) ≤ a)).trans hu
  have hx' : (4:ℝ) ≤ X^4 :=
    le_trans (by norm_num : (4:ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) hx _)
  calc
    _ = 4*(S*(S*a)) := by ring
    _ ≤ X^4*(X^2*X^2) := by gcongr
    _ = _ := by ring

theorem band_endpoints (hs : Within s (2*S)) (hl : ∀ i ∈ s, S ≤ (i:ℝ))
    (a : ℕ) : Band (s.filter fun i => i*a ≠ 1) (max 1 S) a a := by
  refine ⟨le_max_left _ _,dvd_refl _,fun i hi => ?_,fun _ hi => (mem_filter.mp hi).2⟩
  have hh := (mem_filter.mp hi).1
  refine ⟨max_le (by exact_mod_cast (hs i hh).1) (hl i hh),?_⟩
  exact (hs i hh).2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))

theorem restrict_primitive (A : ∀ i, Finset (DC (i*a))) (g : ∀ i, DC (i*a) → ℂ)
    (hA : ∀ i ∈ s, ∀ χ ∈ A i, χ.IsPrimitive ∧ χ ≠ 1) :
    ∑ i ∈ s, ∑ χ ∈ A i, ‖g i χ‖ ≤
      ∑ i ∈ s with i*a ≠ 1, ∑ χ ∈ primitive (i*a), ‖g i χ‖ := by
  rw [sum_filter]
  refine sum_le_sum fun i hi => ?_
  split
  next h =>
    exact sum_le_sum_of_subset_of_nonneg
      (fun χ hχ => (mem_primitive χ).mpr (hA i hi χ hχ).1)
      (fun _ _ _ => norm_nonneg _)
  next h =>
    have he : i*a = 1 := not_not.mp h
    have hu : Subsingleton (DC (i*a)) := by rw [he]; infer_instance
    exact (sum_eq_zero (fun χ hχ => ((hA i hi χ hχ).2 (hu.allEq _ _)).elim)).le

/-- Lemma 10.1. The factor √(Z/X) is the inverse square root of the height
X/Z. The endpoints of the conductor band are both included. -/
theorem lemma_10_1 (hf : BoundedVariationOn φ (Set.Icc 0 1)) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ {Z : ℝ}, 1 ≤ Z → Z ≤ X → ∀ {S : ℝ}, 0 ≤ S →
      ∀ {a : ℕ}, 0 < a → S*a ≤ X^2 → ∀ {s : Finset ℕ}, Within s (2*S) →
      (∀ i ∈ s, S ≤ (i:ℝ)) → ∀ A : ∀ i, Finset (DC (i*a)),
      (∀ i ∈ s, ∀ χ ∈ A i, χ.IsPrimitive ∧ χ ≠ 1) →
      ∑ i ∈ s, ∑ χ ∈ A i, ‖Mixed.D φ X Z χ‖ ≤
        4 * radius φ 1 * X^δ * hybridTarget X Z (S^2*a) := by
  filter_upwards [eventually_ge_atTop (2:ℝ),uniform_band hδ] with X hx hX Z hz hz' S hS
    a ha hu s hs hl A hA
  have : NeZero a := ⟨ha.ne'⟩
  have hx' : 0 < X := by linarith
  have hz₀ : 0 < Z := by linarith
  have hb := (short_grid hz hz').samples hf
  rw [one_mul] at hb
  have hr := hb.nonneg
  have ht := hybrid_nonneg hx'.le hz₀.le (by positivity : 0 ≤ S^2*a)
  by_cases hn : s.Nonempty
  · have hs' : max 1 S ≤ 2*S := by
      obtain ⟨i,hi⟩ := hn
      exact max_le ((show (1:ℝ) ≤ i by exact_mod_cast (hs i hi).1).trans (hs _ hi).2) (by linarith)
    have he : (max 1 S)^2*a ≤ 4*(S^2*a) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs' 2)
        (Nat.cast_nonneg a)).trans_eq (by ring)
    have hh := hX (band_endpoints hs hl a) (he.trans (band_capacity hx hS ha hu)) hz hz' hb
    refine (restrict_primitive A (fun _ => Mixed.D φ X Z) hA).trans (hh.trans ?_)
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hybrid_scale hx'.le hz₀.le he) hr)
      (by positivity : 0 ≤ X^δ)).trans_eq (by ring)
  · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
    positivity

end Height


end
end PrimeVariance
