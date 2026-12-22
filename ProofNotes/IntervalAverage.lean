module

public import ProofNotes.IntervalStage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Average over a single primitive parity -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.IntervalPair
@[expose] public section

open Mixed Vaughan Sift Height
open scoped Moebius SchwartzMap FourierTransform
variable {ι κ : Type*} {F : Finset ι} {G₀ : Finset κ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V W₀ E Δ z x y u v δ ε θ ν : ℝ}
variable {q a d e i j k l m n p r t₀ u₀ h₀ J : ℕ} {s I : Finset ℕ}
variable {f b : ℕ → ℂ} {F₀ : ℝ → ℂ} {Φ W : 𝓢(ℝ,ℂ)} {c σ : Sign}
variable {ω : ι → ℕ → ℂ} {w : ι → ℝ} {a₁ a₂ a₃ : ι → ℂ}
variable {G₁ G₂ G₃ : List Factor} {p₁ p₂ p₃ : Factor}
variable {A₀ B₀ C₀ : ArithmeticFunction ℝ}
open Smooth Exc Translate
variable {χ : DC q} {t₁ o N₀ s₀ l₀ v₀ p₀ : ℕ} {k₀ : ℤ} {φ ψ : ℝ → ℂ}
variable {η ξ ρ α β γ : ℝ}
open MeasureTheory

theorem room_pairing (hf : BoundedVariationOn φ (Set.Icc 0 1)) (hΦ : Cutoff Φ 1)
    (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z H P₀ P : ℝ}, Gap q X Z H P₀ P →
      ∀ {R : ℝ}, Room X Z q R P → 1 ≤ R → R^3 ≤ H →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P (X^ε) → ∀ σ : Sign,
      ‖(∑ χ ∈ family q σ, primeSum φ X Z 1 χ * conj (testSum I b Φ X Z χ)) -
        (family q σ).card * diagonal φ X Z 1 I b Φ‖ ≤ q * Z * ((X^ε)^196/R) := by
  have hw : Cutoff (conjugate Φ) 1 := fun t ht => hΦ t (fun h => ht (by simp [h]))
  filter_upwards [strip_stages hf hw he] with X hh q Z H P₀ P g R hp hr hu I b hi σ
  obtain ⟨A,h⟩ := hh
  rw [error_eq,one_mul]
  exact (finite h g hr hu hp hi.conjugate σ).trans (finite_strip_cost g hr hu h.parts.budget.large)

/-- A convenient form for the sharp test and for subfamilies. -/
theorem room_average (hf : BoundedVariationOn φ (Set.Icc 0 1)) (hΦ : Cutoff Φ 1)
    (hL : 0 < L) {κ : ℝ} (hk : κ < L/3) :
    let ε := (L/3-κ)/199
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z H P₀ P : ℝ}, Gap q X Z H P₀ P →
      X^L ≤ H → Room X Z q (X^(L/3)) P → q%4 ≠ 2 →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P (X^ε) → ∀ σ : Sign,
      ‖average q σ (fun χ => primeSum φ X Z 1 χ * conj (testSum I b Φ X Z χ)) -
        diagonal φ X Z 1 I b Φ‖ ≤ Z * X^(-κ) := by
  intro ε
  have he : 0 < ε := div_pos (sub_pos.mpr hk) (by norm_num)
  filter_upwards [room_pairing hf hΦ he,large_range he,eventually_ge_atTop (1:ℝ)]
    with X h hm hx q Z H P₀ P g hH hp h4 I b hi σ
  have hx' := g.Xpos
  have hz := g.Zpos
  have hlarge := hm g.q_large (g.below.trans g.height) h4 σ
  have hr : 1 ≤ X^(L/3) := Real.one_le_rpow hx (by positivity)
  have heq : (X^(L/3))^3 = X^L := by
    rw [← Real.rpow_mul_natCast hx'.le,show L/3 * (↑(3:ℕ) : ℝ) = L by norm_num]
  apply average_bound hlarge.pos
  refine (h g hp hr (heq.trans_le hH) hi σ).trans ?_
  calc
    _ ≤ (family q σ).card * (X^ε)^3 * Z * ((X^ε)^196/X^(L/3)) := by
      have := hlarge.le
      gcongr
    _ = (family q σ).card * (Z * ((X^ε)^199/X^(L/3))) := by ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_sub hx',
        show ε * (↑(199:ℕ) : ℝ)-L/3 = -κ by unfold ε; norm_num]

end
end PrimeVariance.IntervalPair
