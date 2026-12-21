module

public import PrimeVariance.AmplitudeRange
public import PrimeVariance.Poisson
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Poisson windows with a prescribed logarithmic modulation -/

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

open Smooth

theorem phase_char (x : ℝ) : (𝐞 x:ℂ) = phase x := by
  rw [Real.fourierChar_apply,phase_ofReal,mul_comm (2*π)]

theorem lift_mul (hx : x ≠ 0) (hy : y ≠ 0) (τ : ℝ) :
    liftPhase τ (x*y) = liftPhase τ x * liftPhase τ y := by
  rw [liftPhase,liftPhase,liftPhase,Real.log_mul hx hy,mul_add,phase_add]

theorem liftPhase_smooth (τ : ℝ) (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (liftPhase τ) x := by
  unfold liftPhase phase
  have he : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ => ((τ*Real.log y:ℝ):ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (f:=fun y => τ * Real.log y) x (by fun_prop (disch:=assumption))
  fun_prop (disch := assumption)

def pieces (N : ℝ) : Finset ℕ := (initial (2*N)).filter fun i : ℕ => N/2 ≤ (i:ℝ)

theorem pieces_mem (hn : 0 < N) : i ∈ pieces N ↔ 0 < i ∧ (i:ℝ) ≤ 2*N ∧ N/2 ≤ i := by
  rw [pieces,mem_filter,mem_initial (by positivity),and_assoc]

theorem pieces_within (N : ℝ) : Within (pieces N) (2*N) :=
  fun _ hi => within_initial _ _ (mem_filter.mp hi).1

def evaluation (φ : ℝ → ℂ) (N : ℝ) (i : ℕ) := φ (i/N)

def polynomial (φ : ℝ → ℂ) (N : ℝ) (m : ℤ) {q : ℕ} (χ : DC q) :=
  poly (pieces N) (evaluation φ N) (fun i => χ i * modulation m i)

namespace Narrow
variable (h : Narrow φ)
include h

theorem modulated (τ : ℝ) : Narrow (fun x => φ x * liftPhase τ x) :=
  h.mul fun _ => liftPhase_smooth τ

def testAt (h : Narrow φ) (τ : ℝ) : 𝓢(ℝ,ℂ) :=
  (h.modulated τ).compact.toSchwartzMap (h.modulated τ).smooth

theorem at_point (τ x : ℝ) : h.testAt τ x = φ x * liftPhase τ x := rfl

theorem fourier (τ y : ℝ) : 𝓕 (h.testAt τ) y = oscillation φ τ y := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq,oscillation,
    intervalIntegral.integral_of_le (by norm_num)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    mul_eq_zero_of_left (show φ x = 0 by
      exact Classical.byContradiction fun h' => hx (Set.Ioo_subset_Ioc_self (h.loc h'))) _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Circle.smul_def,smul_eq_mul,phase_char,Real.inner_apply,h.at_point,liftPhase,wave,
    sub_eq_add_neg,phase_add (τ * Real.log x),mul_comm y x]
  ring

theorem supported (hn : 0 < N) {i : ℤ} (hi : φ (i/N) ≠ 0) :
    i ∈ (pieces N).image (Nat.cast : ℕ → ℤ) := by
  obtain ⟨hl,hu⟩ := h.loc hi
  rw [lt_div_iff₀ hn] at hl
  rw [div_lt_iff₀ hn] at hu
  have hh : (0:ℝ) < i := by linarith
  have hi' : 0 < i := Int.cast_pos.mp hh
  refine mem_image.mpr ⟨i.toNat,(pieces_mem hn).mpr ⟨by omega,?_⟩,by omega⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hi'.le]
  exact ⟨hu.le,by linarith⟩

theorem twisted_eq (hn : 0 < N) (m : ℤ) (χ : DC q) :
    polynomial φ N m χ = liftPhase (m/128) N * twisted (h.testAt (m/128)) N χ := by
  have hu : Set.InjOn (Nat.cast : ℕ → ℤ) (pieces N) := Nat.cast_injective.injOn
  rw [polynomial,poly,twisted,tsum_eq_sum (s := (pieces N).image (Nat.cast : ℕ → ℤ)) ?_,sum_image hu,mul_sum]
  · refine sum_congr rfl fun i hi => ?_
    have hi' := (pieces_within N i hi).1
    have hu' : (0:ℝ) < i := by positivity
    have he : liftPhase (m/128) N * liftPhase (m/128) (i/N) = modulation m i := by
      rw [← lift_mul hn.ne' (by positivity),mul_div_cancel₀ _ hn.ne',liftPhase,modulation,
        ite_eq_right hi'.ne']
      congr 1
      ring
    simp only [Int.cast_natCast,h.at_point,evaluation,← he]
    ring
  intro i hi
  have hz : φ (i/N) = 0 := Classical.byContradiction fun hh => hi (h.supported hn hh)
  rw [h.at_point,hz,zero_mul,mul_zero]

end Narrow

end Height


end
end PrimeVariance
