module

public import PrimeVariance.LayerFourth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The hybrid fourth moment on one dyadic block of the dual sum -/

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

def rayKernel (r : ℤ × DC q) (i : ℕ) :=
  conj (film (fun χ : DC q => fun n => χ n) r i)

theorem ray_term_eq (hz : z ≠ 0) (hi : 0 < i) (φ : ℝ → ℂ) (r : ℤ × DC q) :
    liftPhase (r.1/128) z * dualTerm φ z r i =
      factorOut φ (r.1/128) (z*i) * rayKernel r i := by
  rw [dualTerm,factorOut,phase_split hz hi,rayKernel,film,map_mul,Smooth.char_conj]
  have hw : modulation r.1 i * conj (modulation r.1 i) = 1 := by
    rw [Complex.mul_conj',modulation_norm _ hi]; norm_num
  conv_lhs => rw [← mul_one (_*_),← hw]
  ring

theorem ray_norm_eq (hz : z ≠ 0) (hs : Within s M) (φ : ℝ → ℂ) (r : ℤ × DC q) :
    ‖∑ i ∈ s, dualTerm φ z r i‖ =
      ‖∑ i ∈ s, factorOut φ (r.1/128) (z*i) * rayKernel r i‖ := by
  conv_lhs => rw [← one_mul ‖_‖,← liftPhase_norm (r.1/128) z,← norm_mul,mul_sum]
  exact congrArg norm (sum_congr rfl fun i hi => ray_term_eq hz (hs i hi).1 φ r)

theorem ray_unit [NeZero q] (hb : Budget B K) (hj : 0 < J)
    (hm : 0 ≤ M) (hu : M^2 ≤ B) (hs : Within s M) :
    ∑ r ∈ heights J ×ˢ primitive q, ‖∑ i ∈ s, rayKernel r i‖^4 ≤
      K^6*(J*q+M^2)*M^2 := by
  have hh := (local_single q).fourth hb hj hm hu hs (fun _ => 1)
  have he : mass s (fun _ => 1) ≤ M := by simpa [mass] using card_within hs hm
  simp only [rayKernel,← map_sum,Complex.norm_conj]
  simp only [poly,one_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nonneg _ _) he 2)
    (by positivity))

theorem ray_block [NeZero q] (hb : Budget B K) (hj : 0 < J)
    (hf : Profile φ C) (hm : 0 < m) (hr : 0 ≤ R) (hy : 0 < Y)
    (hl : Y ≤ |z| * m) (hp : ∀ t ∈ heights J, Price (t/128) C Y R)
    (hu : (2*(m:ℝ))^2 ≤ B) (hs : InScale s m) :
    ∑ r ∈ heights J ×ˢ primitive q, ‖∑ i ∈ s, dualTerm φ z r i‖^4 ≤
      (3*R)^4 * (K^6*(J*q+(2*(m:ℝ))^2)*(2*(m:ℝ))^2) := by
  have hz : z ≠ 0 := by intro hh; rw [hh,abs_zero,zero_mul] at hl; exact hy.not_ge hl
  have hs' : s ⊆ Ioc (m-1) (2*m) := by
    intro i hi
    obtain ⟨_,hl',hu'⟩ := hs i hi
    have hh : m ≤ i := by exact_mod_cast hl'
    exact mem_Ioc.mpr ⟨by omega,by exact_mod_cast hu'⟩
  have hx : ∀ u ⊆ s, ∑ r ∈ heights J ×ˢ primitive q, ‖∑ i ∈ u, rayKernel r i‖^4 ≤
      K^6*((J:ℝ)*q+(2*(m:ℝ))^2)*(2*(m:ℝ))^2 :=
    fun _ ht => ray_unit (q:=q) hb hj (by positivity) hu (fun i hi => hs.within i (ht hi))
  have he := layer_fourth (J := J) (F := primitive q) (ω := @rayKernel q)
    (hf.layers hm hr hy hl hp) hs' (by positivity) hx
  refine le_trans (le_of_eq ?_) he
  exact sum_congr rfl fun r _ => congrArg (fun x : ℝ => x^4) (ray_norm_eq hz hs.within φ r)

end Height


end
end PrimeVariance
