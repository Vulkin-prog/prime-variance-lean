module

public import PrimeVariance.PoissonWindow
public import PrimeVariance.PowerMeans
public import PrimeVariance.Variation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourth powers with a common majorant for the variation -/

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

theorem variable_fourth {z a : κ → ι → ℂ} {b : κ → ℝ} (hb : 0 ≤ B)
    (hn : ∀ j ∈ G, 0 ≤ b j) (hc : ∑ j ∈ G, b j ≤ C)
    (ha : ∀ j ∈ G, ∀ i ∈ F, ‖a j i‖ ≤ b j)
    (hz : ∀ j ∈ G, ∑ i ∈ F, ‖z j i‖^4 ≤ B) :
    ∑ i ∈ F, ‖∑ j ∈ G, a j i*z j i‖^4 ≤ C^4 * B := by
  have hn' := sum_nonneg hn
  calc
    _ ≤ ∑ i ∈ F, (∑ j ∈ G, b j)^3 * ∑ j ∈ G, b j * ‖z j i‖^4 := by
      refine sum_le_sum fun i hi => ?_
      refine le_trans ?_ (Sift.average_fourth hn (fun j => ‖z j i‖))
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans ?_) 4
      exact sum_le_sum fun j hj => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (ha j hj i hi) (norm_nonneg _)
    _ ≤ (∑ j ∈ G, b j)^3 * ∑ j ∈ G, b j * B := by
      rw [← mul_sum,sum_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun j hj => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hz j hj) (hn _ hj)
    _ ≤ _ := by
      rw [← sum_mul,← mul_assoc,← pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn' hc _) hb

theorem layer_fourth {f : ℕ → ℤ → ℂ} {ω : ℤ × ι → ℕ → ℂ}
    (hl : Layers t (heights J) f V) (hs : s ⊆ t) (hb : 0 ≤ B)
    (hz : ∀ u ⊆ s, ∑ r ∈ heights J ×ˢ F, ‖∑ i ∈ u, ω r i‖^4 ≤ B) :
    ∑ r ∈ heights J ×ˢ F, ‖∑ i ∈ s, f i r.1 * ω r i‖^4 ≤ V^4 * B := by
  obtain ⟨a,w,hn,hw,ha,he⟩ := hl
  let z (j : ℕ) (r : ℤ × ι) := ∑ i ∈ s with i ≤ j, ω r i
  have h (r : ℤ × ι) (hr : r ∈ heights J ×ˢ F) :
      ∑ i ∈ s, f i r.1 * ω r i = ∑ j ∈ t, a j r.1 * z j r := by
    conv_rhs =>
      unfold z
      simp only [mul_sum,sum_filter,mul_ite,mul_zero]
      rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [he i (hs hi) r.1 (mem_product.mp hr).1,sum_mul,sum_filter]
  rw [sum_congr rfl (fun r hr => congrArg (fun x : ℂ => ‖x‖^4) (h r hr))]
  exact variable_fourth (z := z) (a := fun j r => a j r.1) hb hn hw
    (fun j hj _ hr => ha j hj _ (mem_product.mp hr).1)
    (fun _ _ => hz _ (filter_subset _ _))

theorem Profile.layers (hf : Profile φ C) (hm : 0 < m) (hr : 0 ≤ R) (hy : 0 < Y)
    (hl : Y ≤ |z| * m) (hp : ∀ t ∈ heights J, Price (t/128) C Y R) :
    Layers (Ioc (m-1) (2*m)) (heights J) (fun i t => factorOut φ (t/128) (z*i)) (3*R) := by
  have h₀ : (0:ℝ) < m := by positivity
  apply layers_of_diff hr (by positivity) (g := fun _ => R/m)
  · intro i hi t ht
    have hi' := (mem_Ioc.mp hi).1
    exact (hp t ht).envelope hf.basic hy hl (by exact_mod_cast (show m ≤ i by omega))
  · exact fun _ _ => by positivity
  · intro i hi t ht
    have hi' := (mem_Ico.mp hi).1
    rw [Nat.cast_add,Nat.cast_one]
    exact (hp t ht).variation hf hy h₀ hl (by exact_mod_cast (show m ≤ i by omega))
  · rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
    have hc : ((2*m-(m-1+1):ℕ):ℝ) ≤ 2*m := by exact_mod_cast Nat.sub_le (2*m) (m-1+1)
    exact (add_le_add_left (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ R/m)) _).trans_eq
      (by field_simp; ring)

end Height


end
end PrimeVariance
