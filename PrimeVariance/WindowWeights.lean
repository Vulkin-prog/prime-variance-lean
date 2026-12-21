module

public import PrimeVariance.WindowPrefix
public import PrimeVariance.Hybrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restoring bounded variation with one majorant for the entire family -/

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

theorem abel_family (ha : Samples o p f A) (hb : 0 ≤ B)
    (h : ∀ j ∈ Ioc o p, ∑ i ∈ F, ‖∑ n ∈ Ioc o j, ω i n‖ ≤ B) :
    ∑ i ∈ F, ‖∑ n ∈ Ioc o p, ω i n * f n‖ ≤ B*(2*A) := by
  have hh := ha.nonneg
  have hl : Layers (Ioc o p) {0} (fun n _ => f n) (2*A) := by
    refine layers_of_diff (g := fun j => ‖f (j+1) - f j‖) hh (by positivity)
      (fun i hi _ _ => ha.sup _ hi) (fun _ _ => norm_nonneg _) (fun _ _ _ _ => le_rfl) ?_
    rw [two_mul]
    exact add_le_add_left ha.variation _
  obtain ⟨z,C,hc,hs,hz,he⟩ := hl
  have hi (i : ι) := separate he (ω i) (fun _ => 1)
  simp only [sum_singleton,mul_one] at hi
  simp_rw [hi]
  calc
    _ ≤ ∑ i ∈ F, ∑ j ∈ Ioc o p, ‖∑ n ∈ Ioc o j, ω i n‖*C j := by
      refine sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      rw [norm_mul,interval_prefix hj]
      exact mul_le_mul_of_nonneg_left (hz _ hj _ (mem_singleton_self _)) (norm_nonneg _)
    _ ≤ B * ∑ j ∈ Ioc o p, C j := by
      rw [sum_comm,mul_sum]
      exact sum_le_sum fun j hj => by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (h j hj) (hc j hj)
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hb

theorem HybridData.weighted (h : HybridData F ω D X H T K l)
    (ha : Samples ⌊X⌋₊ ⌊X+Z⌋₊ f A) (hz : 1 ≤ Z) (hu : Z ≤ X) :
    ∑ i ∈ F, ‖∑ n ∈ interval X Z, mangoldtWeight f n * ω i n‖ ≤
      K^179 * intervalTerm H D (Z/X) * (2*A) := by
  have he := h.dpos.trans_le (h.term (zero_le_one.trans hz))
  have hk := h.parts.budget.pos
  have hh (j : ℕ) (hj : j ∈ Ioc ⌊X⌋₊ ⌊X+Z⌋₊) :
      ∑ i ∈ F, ‖∑ n ∈ Ioc ⌊X⌋₊ j, (Λ n:ℂ)*ω i n‖ ≤ K^179*intervalTerm H D (Z/X) := by
    obtain ⟨hl,hh⟩ := mem_Ioc.mp hj
    exact h.prefix_prime ⟨hz,hu,hl,(Nat.cast_le.mpr hh).trans (Nat.floor_le (by linarith))⟩
  refine le_trans (le_of_eq ?_) (abel_family (ω:=fun i n => (Λ n:ℂ)*ω i n)
    ha (by positivity) hh)
  exact sum_congr rfl fun _ _ => congrArg norm (sum_congr rfl fun _ _ => mul_right_comm _ _ _)

theorem HybridData.written (h : HybridData F ω D X H T K l)
    (hf : BoundedVariationOn φ (Set.Icc 0 1)) (hz : 1 ≤ Z) (hu : Z ≤ X) :
    ∑ i ∈ F, ‖∑ n ∈ interval X Z, mangoldtWeight (sample φ X Z) n * ω i n‖ ≤
      K^179 * intervalTerm H D (Z/X) * (2*radius φ 1) := by
  have ha := (short_grid hz hu).samples hf
  rw [one_mul] at ha
  exact h.weighted ha hz hu

theorem band_twists
    (h : HybridData univ (LargeSieve.values (fun i : ↥s => i.val*a)) (S^2*e) X H T K l)
    (ha : Samples ⌊X⌋₊ ⌊X+Z⌋₊ f A) (hz : 1 ≤ Z) (hu : Z ≤ X) :
    ∑ i ∈ s, ∑ χ ∈ primitive (i*a), ‖∑ n ∈ interval X Z, mangoldtWeight f n * χ n‖ ≤
      K^179 * intervalTerm H (S^2*e) (Z/X) * (2*A) := by
  have hh := h.weighted ha hz hu
  rw [Fintype.sum_sigma] at hh
  rw [← sum_coe_sort s]
  refine le_trans (le_of_eq ?_) hh
  exact sum_congr rfl fun i _ => by rw [← sum_coe_sort (primitive (i.val*a))]; rfl

end Height


end
end PrimeVariance
