module

public import PrimeVariance.WaveSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform variation after removal of the logarithmic phase -/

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

structure Profile (φ : ℝ → ℂ) (C : ℝ) : Prop where
  basic : Amplitude φ C
  lifted : Amplitude (rise φ) C
  lower : ∃ ψ : ℝ → ℂ, Amplitude ψ C ∧ Amplitude (rise ψ) C ∧
    ∀ x ∈ arcSet, φ x = x * ψ x

theorem Profile.tail (hp : Profile φ C) (hy : y ≠ 0) (ht : 4*|τ| ≤ |y|) :
    ‖oscillation φ τ y‖ ≤ 512*C*(1+|τ|)/|y|^2 := by
  obtain ⟨ψ,h₁,h₂,he⟩ := hp.lower
  exact wave_tail h₁ h₂ he hy ht

theorem liftPhase_norm (τ x : ℝ) : ‖liftPhase τ x‖ = 1 := phase_norm _

theorem factorOut_norm (φ : ℝ → ℂ) (τ x : ℝ) :
    ‖factorOut φ τ x‖ = ‖oscillation φ τ x‖ := by
  rw [factorOut,norm_mul,liftPhase_norm,one_mul]

theorem factorOut_scaled (ha : Amplitude φ C) (τ : ℝ) (hz : z ≠ 0) (hx : 0 < x) :
    HasDerivAt (fun x => factorOut φ τ (z*x)) (-factorOut (rise φ) τ (z*x)/x) x := by
  have hd := (factorOut_deriv ha τ (mul_ne_zero hz hx.ne')).scomp x
    ((hasDerivAt_id' x).const_mul z)
  convert hd using 1
  · rfl
  simp only [Complex.real_smul,Complex.ofReal_mul,mul_one]
  field_simp

def Price (τ C Y R : ℝ) :=
  64*C/√Y ≤ R ∨ (4*|τ| ≤ Y ∧ 512*C/Y ≤ R)

theorem Price.covers (hp : Price τ C Y R) (ha : Amplitude φ C)
    (hy : 0 < Y) (hz : Y ≤ |y|) : ‖factorOut φ τ y‖ ≤ R := by
  have hc := ha.nn
  have h₀ := abs_pos.mp (hy.trans_le hz)
  rw [factorOut_norm]
  rcases hp with hh|⟨ht,hh⟩
  · exact (ha.uniform τ h₀).trans (le_trans (by gcongr) hh)
  exact (ha.far h₀ (ht.trans hz)).trans (le_trans (by gcongr) hh)

theorem Price.envelope (hp : Price τ C Y R) (ha : Amplitude φ C)
    (hy : 0 < Y) (hl : Y ≤ |z| * M) (hx : M ≤ x) :
    ‖factorOut φ τ (z*x)‖ ≤ R :=
  hp.covers ha hy (by
    rw [abs_mul]
    exact hl.trans (mul_le_mul_of_nonneg_left (hx.trans (le_abs_self _)) (abs_nonneg _)))

theorem Price.variation (hp : Price τ C Y R) (hf : Profile φ C)
    (hy : 0 < Y) (hm : 0 < M) (hl : Y ≤ |z| * M) (hx : M ≤ x) :
    ‖factorOut φ τ (z*(x+1))-factorOut φ τ (z*x)‖ ≤ R/M := by
  have hz : z ≠ 0 := by intro hh; rw [hh,abs_zero,zero_mul] at hl; exact hy.not_ge hl
  have hr := (norm_nonneg _).trans (hp.envelope hf.basic hy hl hx)
  let f := fun t => factorOut φ τ (z*t)
  let g := fun t : ℝ => -factorOut (rise φ) τ (z*t)/t
  have hd (t : ℝ) (ht : t ∈ Set.Ici M) : HasDerivWithinAt f (g t) (Set.Ici M) t :=
    (factorOut_scaled hf.basic τ hz (hm.trans_le ht)).hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Set.Ici M) : ‖g t‖ ≤ R/M := by
    have hu : M ≤ t := ht
    rw [show g t = _ from rfl,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (hm.trans_le hu)]
    exact (div_le_div_of_nonneg_right (hp.envelope hf.lifted hy hl hu) (hm.le.trans hu)).trans (div_le_div_of_nonneg_left hr hm hu)
  have hh := (convex_Ici M).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (show x ∈ Set.Ici M from hx) (show x+1 ∈ Set.Ici M from by simp; linarith)
  simpa only [add_sub_cancel_left,add_sub_cancel_right,norm_one,mul_one] using hh

theorem phase_split (h : z ≠ 0) (hi : 0 < i) (m : ℤ) :
    liftPhase (m/128) (z*i) = liftPhase (m/128) z * modulation m i := by
  rw [liftPhase,liftPhase,Real.log_mul h (by positivity),modulation,ite_eq_right hi.ne',← phase_add]
  congr 1
  ring

end Height


end
end PrimeVariance
