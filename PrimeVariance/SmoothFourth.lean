module

public import PrimeVariance.LongCompletion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Partial summation for the fourth moment of a smooth factor -/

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
variable {h b₁ b₂ l₁ l₂ r₁ r₂ : ℕ}

open Vaughan

theorem sample_coeffs (h : Samples 0 m f K) :
    ∃ b : ℕ → ℂ, (∑ j ∈ Ioc 0 m, ‖b j‖) ≤ 2*K ∧
      ∀ n ∈ Ioc 0 m, f n = ∑ j ∈ Ioc 0 m with n ≤ j, b j := by
  have hk := h.nonneg
  have hl : Layers (Ioc 0 m) {0} (fun n _ => f n) (2*K) := by
    refine layers_of_diff (g := fun j => ‖f (j+1) - f j‖) hk (by positivity)
      (fun i hi _ _ => h.sup _ hi) (fun _ _ => norm_nonneg _) (fun _ _ _ _ => le_rfl) ?_
    rw [two_mul]
    exact add_le_add_left h.variation _
  obtain ⟨z,C,_,hs,hz,he⟩ := hl
  exact ⟨fun j => z j 0,(sum_le_sum fun j hj => hz j hj _ (mem_singleton_self _)).trans hs,
    fun n hn => he n hn _ (mem_singleton_self _)⟩

theorem poly_prefixes (h : ∀ n ∈ s, f n = ∑ j ∈ t with n ≤ j, b j) (g : ℕ → ℂ) :
    poly s f g = ∑ j ∈ t, b j * ∑ n ∈ s with n ≤ j, g n := by
  simp only [poly,sum_filter,mul_sum]
  rw [sum_comm (s := t)]
  refine sum_congr rfl fun n hn => ?_
  simp only [h n hn,sum_filter,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]

theorem smooth_fourth [NeZero q] (hb : Bounds X K) (hk : 4 ≤ K) (hq : 2*(q:ℝ) ≤ X)
    (hq' : q ≠ 1) (ht : 0 ≤ T) (hs : Solid s) (hu : Within s T)
    (hf : Simple A₀ T K) :
    ∑ χ ∈ primitive q, ‖poly s (lift A₀) (fun i => χ i)‖^4 ≤
      131072*K^13*q*s.card^2 := by
  obtain ⟨b,hb',he⟩ := sample_coeffs (hf _ (Nat.floor_le ht))
  have hg (n : ℕ) (hn : n ∈ s) : lift A₀ n = ∑ j ∈ Ioc 0 ⌊T⌋₊ with n ≤ j, b j :=
    he n (mem_Ioc.mpr ⟨(hu _ hn).1,(Nat.le_floor_iff ht).mpr (hu _ hn).2⟩)
  simp_rw [poly_prefixes hg]
  have hK := hb.pos
  have hh : 131072*K^13*q*s.card^2 = (2*K)^4*(8192*K^9*q*s.card^2) := by ring
  rw [hh]
  refine power_sum (by positivity) hb' ?_
  intro j _
  refine (solid_fourth hb hk hq hq' (hs.init j) (fun n hn => (hu n (mem_filter.mp hn).1).1)).trans ?_
  gcongr
  exact filter_subset (fun n => n ≤ j) s

end Sift


end
end PrimeVariance
