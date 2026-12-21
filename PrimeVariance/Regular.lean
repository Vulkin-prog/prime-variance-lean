module

public import PrimeVariance.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite differences for the product of two variables -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

namespace Exc

open scoped SchwartzMap
variable {W V : ℝ → ℂ} {A B C : ℝ}

/-- Two bounded derivatives, with a common constant. -/
structure Regular (W : ℝ → ℂ) (A : ℝ) : Prop where
  nn : 0 ≤ A
  sup : ∀ x, ‖W x‖ ≤ A
  diff : ∃ V U : ℝ → ℂ, (∀ x, HasDerivAt W (V x) x) ∧ (∀ x, HasDerivAt V (U x) x) ∧
    (∀ x, ‖V x‖ ≤ A) ∧ (∀ x, ‖U x‖ ≤ A)

theorem diff_bound (h : ∀ x, HasDerivAt W (V x) x) (hb : ∀ x, ‖V x‖ ≤ A) (s t : ℝ) :
    ‖W s - W t‖ ≤ A * |s-t| := by
  rw [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (h x).differentiableAt) (fun x _ => by rw [(h x).deriv]; exact hb _)
    convex_univ (Set.mem_univ _) (Set.mem_univ _)

theorem Regular.lipschitz (h : Regular W A) (s t : ℝ) : ‖W s - W t‖ ≤ A*|s-t| := by
  obtain ⟨_,_,h₁,_,hb,_⟩ := h.diff
  exact diff_bound h₁ hb _ _

theorem Regular.rectangle (h : Regular W A) (s t y : ℝ) :
    ‖(W (s+y) - W s) - (W (t+y) - W t)‖ ≤ A*|y| * |s-t| := by
  obtain ⟨V,U,h₁,h₂,_,hb⟩ := h.diff
  have hd (x : ℝ) : HasDerivAt (fun x => W (x+y) - W x) (V (x+y) - V x) x :=
    ((h₁ (x+y)).comp_add_const x y).sub (h₁ x)
  exact diff_bound hd (fun x => by simpa only [add_sub_cancel_left] using diff_bound h₂ hb (x+y) x) _ _

theorem Regular.add (h : Regular W A) (g : Regular V B) :
    Regular (fun x => W x + V x) (A+B) := by
  have ha := add_nonneg h.nn g.nn
  obtain ⟨W₁,W₂,h₁,h₂,b₁,b₂⟩ := h.diff
  obtain ⟨V₁,V₂,g₁,g₂,c₁,c₂⟩ := g.diff
  exact ⟨ha,fun x => (norm_add_le _ _).trans (add_le_add (h.sup _) (g.sup _)),
    fun x => W₁ x + V₁ x,fun x => W₂ x + V₂ x,
    fun x => (h₁ x).add (g₁ x),fun x => (h₂ x).add (g₂ x),
    fun x => (norm_add_le _ _).trans (add_le_add (b₁ x) (c₁ x)),
    fun x => (norm_add_le _ _).trans (add_le_add (b₂ x) (c₂ x))⟩

theorem Regular.mul (h : Regular W A) {z : ℂ} (hz : ‖z‖ ≤ B) :
    Regular (fun x => z * W x) (B*A) := by
  have hb := (norm_nonneg _).trans hz
  have he (v : ℂ) (hv : ‖v‖ ≤ A) : ‖z*v‖ ≤ B*A := by
    rw [norm_mul]; exact mul_le_mul hz hv (norm_nonneg _) hb
  obtain ⟨W₁,W₂,h₁,h₂,b₁,b₂⟩ := h.diff
  exact ⟨mul_nonneg hb h.nn,fun x => he _ (h.sup _),fun x => z*W₁ x,fun x => z*W₂ x,
    fun x => (h₁ x).const_mul z,fun x => (h₂ x).const_mul z,
    fun x => he _ (b₁ x),fun x => he _ (b₂ x)⟩

/-- Only three bounded derivatives of the cutoff enter the separation. -/
theorem regular_shifts (Φ : 𝓢(ℝ, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ u : ℝ, Regular (fun x => Φ (x+u)) C) ∧
      ∀ u v : ℝ, Regular (fun x => Φ (x+u) - Φ (x+v)) (C*|u-v|) := by
  let V := SchwartzMap.derivCLM ℂ ℂ Φ
  let U := SchwartzMap.derivCLM ℂ ℂ V
  let C := cutoffSize Φ + cutoffSize V + cutoffSize U
  have h₀ := size_nonneg Φ
  have h₁ := size_nonneg V
  have h₂ := size_nonneg U
  have hc : 0 ≤ C := by unfold C; positivity
  have he (F : 𝓢(ℝ, ℂ)) (hf : cutoffSize F ≤ C) (x : ℝ) : ‖F x‖ ≤ C :=
    (F.norm_le_seminorm ℝ x).trans ((le_add_of_nonneg_right (apply_nonneg _ _)).trans hf)
  have hl (F : 𝓢(ℝ, ℂ)) (hf : cutoffSize F ≤ C) (u v x : ℝ) :
      ‖F (x+u) - F (x+v)‖ ≤ C*|u-v| := by
    apply (lipschitz_size F _ _).trans
    rw [add_sub_add_left_eq_sub]
    exact mul_le_mul_of_nonneg_right hf (abs_nonneg _)
  have hp : cutoffSize Φ ≤ C := by unfold C; linarith
  have hv : cutoffSize V ≤ C := by unfold C; linarith
  have hu : cutoffSize U ≤ C := by unfold C; linarith
  have hd (u x : ℝ) : HasDerivAt (fun x => Φ (x+u)) (V (x+u)) x := by
    rw [show V (x+u) = _ from SchwartzMap.derivCLM_apply ℂ Φ _]
    exact (Φ.hasDerivAt _).comp_add_const _ _
  have hd' (u x : ℝ) : HasDerivAt (fun x => V (x+u)) (U (x+u)) x := by
    rw [show U (x+u) = _ from SchwartzMap.derivCLM_apply ℂ V _]
    exact (V.hasDerivAt _).comp_add_const _ _
  exact ⟨C,hc,fun u => ⟨hc,fun _ => he Φ hp _,fun x => V (x+u),fun x => U (x+u),
    hd u,hd' u,fun _ => he V hv _,fun _ => he U hu _⟩,
    fun u v => ⟨by positivity,hl Φ hp u v,fun x => V (x+u) - V (x+v),
      fun x => U (x+u) - U (x+v),fun x => (hd u x).sub (hd v x),
      fun x => (hd' u x).sub (hd' v x),hl V hv u v,hl U hu u v⟩⟩


end Exc

end Mixed

end
end PrimeVariance
