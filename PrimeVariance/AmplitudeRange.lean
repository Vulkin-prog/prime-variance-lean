module

public import PrimeVariance.WaveVariation
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One uniform amplitude bound for a compactly supported weight -/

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

structure Narrow (φ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  support : tsupport φ ⊆ Set.Ioo (1/2) 2

theorem Amplitude.mono (h : Amplitude φ C) (he : C ≤ B) : Amplitude φ B :=
  ⟨h.nn.trans he,h.lo,h.hi,h.diff,h.prime,fun _ hx => (h.size _ hx).trans he,
    fun _ hx => (h.variation _ hx).trans he⟩

theorem Profile.mono (h : Profile φ C) (he : C ≤ B) : Profile φ B := by
  obtain ⟨ψ,h₁,h₂,hh⟩ := h.lower
  exact ⟨h.basic.mono he,h.lifted.mono he,ψ,h₁.mono he,h₂.mono he,hh⟩

namespace Narrow
variable (h : Narrow φ)
include h

theorem loc (hx : φ x ≠ 0) : x ∈ Set.Ioo (1/2:ℝ) 2 := h.support (subset_tsupport _ hx)

theorem compact : HasCompactSupport φ :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun _ hx => Set.Ioo_subset_Icc_self (h.loc hx))

theorem mul (hk : ∀ x : ℝ, x ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) ψ x) :
    Narrow (fun x => φ x * ψ x) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,tsupport_mul_subset_left.trans h.support⟩
  by_cases hx : x ∈ tsupport φ
  · have h₀ : 0 < x := lt_trans (by norm_num) (h.support hx).1
    exact (h.smooth.contDiffAt).mul (hk _ h₀.ne')
  have he := notMem_tsupport_iff_eventuallyEq.mp hx
  refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [he] with y hy
  exact (congrArg (· * ψ y) hy).trans (zero_mul _)

theorem next : Narrow (rise φ) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := (contDiff_infty_iff_deriv.mp h.smooth).2
  refine ⟨h.smooth.add (Complex.ofRealCLM.contDiff.mul hd),?_⟩
  exact (tsupport_add φ (fun x => x * deriv φ x)).trans
    (Set.union_subset h.support (tsupport_mul_subset_right.trans
      (tsupport_deriv_subset.trans h.support)))

theorem amplitude : ∃ C, Amplitude φ C := by
  have hd := (contDiff_infty_iff_deriv.mp h.smooth).2.continuous
  obtain ⟨B,hB⟩ := (show IsCompact arcSet from isCompact_Icc).exists_bound_of_continuousOn
    h.smooth.continuous.continuousOn
  obtain ⟨A,hA⟩ := (show IsCompact arcSet from isCompact_Icc).exists_bound_of_continuousOn
    hd.continuousOn
  refine ⟨max 0 (max B A),le_max_left _ _,?_,?_,
    (contDiff_infty_iff_deriv.mp h.smooth).1,hd,fun x hx =>
      (hB x hx).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun x hx => (hA x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · exact Classical.byContradiction fun hh => lt_irrefl _ (h.loc hh).1
  · exact Classical.byContradiction fun hh => lt_irrefl _ (h.loc hh).2

theorem profile : ∃ C, Profile φ C := by
  let ψ := fun x : ℝ => φ x * (x:ℂ)⁻¹
  have hψ : Narrow ψ := h.mul (ψ := fun x : ℝ => (x:ℂ)⁻¹)
    fun x hx => Complex.ofRealCLM.contDiff.contDiffAt.inv (by simpa)
  obtain ⟨A,hA⟩ := h.amplitude
  obtain ⟨B,hB⟩ := h.next.amplitude
  obtain ⟨C,hC⟩ := hψ.amplitude
  obtain ⟨D,hD⟩ := hψ.next.amplitude
  have := hA.nn
  have := hB.nn
  have := hC.nn
  have := hD.nn
  refine ⟨A+B+C+D,hA.mono (by linarith),hB.mono (by linarith),ψ,hC.mono (by linarith),
    hD.mono (by linarith),fun x hx => ?_⟩
  have := arc_pos hx
  unfold ψ
  field_simp

end Narrow

end Height


end
end PrimeVariance
