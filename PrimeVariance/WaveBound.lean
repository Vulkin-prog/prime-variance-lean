module

public import PrimeVariance.LogWave
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform estimates through the stationary phase range -/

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

namespace Amplitude
variable (ha : Amplitude φ C)
include ha

theorem pointwise (hx : x ∈ arcSet) (hy : y ≠ 0)
    (hu : |(τ-y*x)/((τ-y*x)^2+|y|)| ≤ E) :
    ‖remainderAt φ τ y x * wave τ y x‖ ≤ C*(3*E + 10*remnant τ y x) := by
  have hc := ha.nn
  have he := (abs_nonneg _).trans hu
  have hr := remnant_nn τ y x
  have hh := ha.size x hx
  obtain ⟨hl,hd⟩ := slope_le hx hy hu
  have hs : ‖spin‖ ≤ 8 := by rw [spin_norm]; linarith [Real.pi_lt_four]
  rw [norm_mul,wave_norm,mul_one,remainderAt]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_right (norm_add_le _ _) _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  calc
    _ ≤ 8*C*remnant τ y x + (C*(2*E) + C*(E+2*remnant τ y x)) :=
      add_le_add (by gcongr) (add_le_add
        (mul_le_mul (ha.variation x hx) hl (abs_nonneg _) hc)
        (mul_le_mul hh hd (abs_nonneg _) hc))
    _ = _ := by ring

theorem general (hy : y ≠ 0) (hu : ∀ x ∈ arcSet, |(τ-y*x)/((τ-y*x)^2+|y|)| ≤ E) :
    ‖oscillation φ τ y‖ ≤ C*((3/2)*(3*E)+10*(∫ x in (1/2:ℝ)..2, remnant τ y x)) := by
  have hc := remnant_continuous τ hy
  refine (le_mul_of_one_le_left (norm_nonneg _) spin_one).trans ?_
  rw [← norm_mul,cancellation ha τ hy,oscillation]
  have hi := intervalIntegral.norm_integral_le_of_norm_le
    («μ» := volume) (a := 1/2) (b := 2) (by norm_num)
    (Eventually.of_forall (fun x hx => ha.pointwise (Set.Ioc_subset_Icc_self hx)
      hy (hu x (Set.Ioc_subset_Icc_self hx))))
    (by exact (continuous_const.mul (continuous_const.add
      (continuous_const.mul hc))).intervalIntegrable _ _)
  refine hi.trans_eq ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (f := fun _ => 3*E) (g := fun x => 10*remnant τ y x) intervalIntegrable_const
      ((continuous_const.mul hc).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul]
  ring

theorem uniform (τ : ℝ) (hy : y ≠ 0) :
    ‖oscillation φ τ y‖ ≤ 64*C/√|y| := by
  have h := ha.general (τ := τ) hy (fun x _ => coefficient_bound τ x hy)
  refine h.trans ?_
  have hc := ha.nn
  have hh : (∫ x in (1/2:ℝ)..2, remnant τ y x) ≤ 4/√|y| :=
    (remnant_integral τ hy).trans (div_le_div_of_nonneg_right Real.pi_lt_four.le (by positivity))
  rw [show 64*C/√|y| = C*(64*(1/√|y|)) by ring]
  rw [show 4/√|y| = 4*(1/√|y|) by ring] at hh
  exact mul_le_mul_of_nonneg_left (by linarith only [hh,show 0 ≤ 1/√|y| by positivity]) hc

theorem far (hy : y ≠ 0) (ht : 4*|τ| ≤ |y|) :
    ‖oscillation φ τ y‖ ≤ 512*C/|y| := by
  refine (ha.general hy (fun _ hx => far_coefficient hx hy ht)).trans ?_
  rw [show 512*C/|y| = C*(512*(1/|y|)) by ring]
  have hh := far_integral hy ht
  rw [show 24/|y| = 24*(1/|y|) by ring] at hh
  rw [show 4/|y| = 4*(1/|y|) by ring]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [hh,show 0 ≤ 1/|y| by positivity]) ha.nn

end Amplitude

end Height


end
end PrimeVariance
