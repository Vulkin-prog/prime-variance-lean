module

public import PrimeVariance.TwistedWindow
public import PrimeVariance.SmoothMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dual expansion on the two signed frequency rays -/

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


open Smooth Paired

def dualTerm (φ : ℝ → ℂ) (z : ℝ) (r : ℤ × DC q) (i : ℕ) :=
  r.2⁻¹ i * oscillation φ (r.1/128) (z*i)

def dualRay (φ : ℝ → ℂ) (z : ℝ) (r : ℤ × DC q) :=
  ∑' i : ℕ, dualTerm φ z r (i+1)

namespace Narrow
variable (h : Narrow φ)
include h

theorem dual_sample (hz : 0 < z) (m : ℤ) (i : ℕ) :
    Paired.sample (𝓕 (h.testAt (m/128))) (1/z) i =
      oscillation φ (m/128) (z*((i+1:ℕ):ℝ)) ∧
    Paired.sample (Smooth.reflect (𝓕 (h.testAt (m/128)))) (1/z) i =
      oscillation φ (m/128) (-z*((i+1:ℕ):ℝ)) := by
  simp only [Paired.sample,Smooth.reflect_apply,h.fourier,Nat.cast_add,Nat.cast_one]
  constructor <;> congr 1 <;> field_simp

theorem summable_ray (hz : z ≠ 0) (r : ℤ × DC q) :
    Summable fun i : ℕ => dualTerm φ z r (i+1) := by
  have ha (W : 𝓢(ℝ,ℂ)) := positive_summable W (one_div_pos.mpr (abs_pos.mpr hz))
    (ω := fun i : ℕ => r.2⁻¹ i) (fun _ => (r.2⁻¹).norm_le_one _)
  rcases lt_or_gt_of_ne hz with hh|hh
  · apply (ha (Smooth.reflect (𝓕 (h.testAt (r.1/128))))).congr
    intro i
    rw [(h.dual_sample (abs_pos.mpr hz) _ i).2,abs_of_neg hh,neg_neg]
    rfl
  · apply (ha (𝓕 (h.testAt (r.1/128)))).congr
    intro i
    rw [(h.dual_sample (abs_pos.mpr hz) _ i).1,abs_of_pos hh]
    rfl

theorem poisson_rays [NeZero q] (hn : 0 < N) (hq : q ≠ 1) (m : ℤ)
    (hc : χ.IsPrimitive) :
    ‖polynomial φ N m χ‖^4 = (N^2/q)^2 *
      ‖dualRay φ (N/q) (m,χ) + χ⁻¹ (-1) * dualRay φ (-(N/q)) (m,χ)‖^4 := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have hz := div_pos hn hq'
  rw [h.twisted_eq hn, norm_mul,liftPhase_norm,one_mul,show (4:ℕ) = 2*2 by decide,
    pow_mul, norm_twisted_poisson _ hn hc, mul_pow, ← pow_mul,
    twisted_split_sign _ (div_pos hq' hn) _ hq,← one_div_div N (q:ℝ)]
  have h₁ : positive (𝓕 (h.testAt (m/128))) (1/(N/q)) (fun i => χ⁻¹ i) =
      dualRay φ (N/q) (m,χ) :=
    tsum_congr fun i => congrArg (χ⁻¹ (i+1:ℕ) * ·) (h.dual_sample hz m i).1
  have h₂ : positive (Smooth.reflect (𝓕 (h.testAt (m/128)))) (1/(N/q))
      (fun i => χ⁻¹ i) = dualRay φ (-(N/q)) (m,χ) :=
    tsum_congr fun i => congrArg (χ⁻¹ (i+1:ℕ) * ·) (h.dual_sample hz m i).2
  rw [h₁,h₂]

end Narrow

end Height


end
end PrimeVariance
