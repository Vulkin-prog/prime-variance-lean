module

public import ProofNotes.IntervalPrefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Length of the support of a translated edge -/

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
open Smooth Paired Exc Translate
variable {χ : DC q} {t₁ o N₀ s₀ l₀ v₀ p₀ : ℕ} {k₀ : ℤ} {φ ψ : ℝ → ℂ}
variable {η ξ ρ α β γ : ℝ}

/-- Only the length is constrained. The location may depend on the sign. -/
def Concentrated (W : 𝓢(ℝ,ℂ)) (u : ℝ) : Prop :=
  ∀ t y, W t ≠ 0 → W y ≠ 0 → t-y ≤ 4*u

theorem Concentrated.conj (hw : Concentrated W u) :
    Concentrated (Smooth.conjugate W) u := by
  intro t y ht hy
  exact hw t y (by simpa using ht) (by simpa using hy)

theorem Concentrated.reflected (hw : Concentrated W u) :
    Concentrated (Smooth.reflect W) u := by
  intro t y ht hy
  simpa only [neg_sub_neg] using hw (-y) (-t) hy ht

theorem compact_conj (hc : Compact W) : Compact (Smooth.conjugate W) := by
  intro t ht
  simp [hc t ht]

theorem compact_reflected (hc : Compact W) : Compact (Smooth.reflect W) :=
  fun t ht => hc (-t) (by rwa [abs_neg])

theorem uniform_grid (hc : Compact W) (hw : GridVariation W A) (t : ℝ) : ‖W t‖ ≤ A := by
  let y (i : ℕ) := t + i*(|t|+5)
  have hy : Monotone y := by
    intro i j hij
    unfold y
    gcongr
  have he : 4 < |t+(|t|+5)| := lt_of_lt_of_le (by linarith [neg_le_abs t]) (le_abs_self _)
  simpa [y,hc _ he] using hw y (.inl hy) 1

theorem line_in_strip (hx : 0 < X) (hz : 0 < Z) (hΦ : Cutoff Φ 1)
    (hj : j ∈ interval X Z) {t : ℝ} (ht : line c f (squeezed Φ hx hz) X j t ≠ 0) :
    offset c X Z ≤ t*X ∧ t*X ≤ offset c X Z + 4*Z := by
  rw [line_apply] at ht
  obtain ⟨hl,hu⟩ := hΦ _ (right_ne_zero_of_mul ht)
  have he : Z * argument c X Z j t = t*X + (orient c j : ℝ) - X := by
    unfold argument displacement
    field_simp
    ring
  have hl' := mul_pos hz hl
  have hu' := mul_le_mul_of_nonneg_left hu hz.le
  rw [he] at hl' hu'
  have hj₁ := (Nat.floor_lt hx.le).mp (mem_Ioc.mp hj).1
  have hj₂ := (Nat.cast_le.mpr (mem_Ioc.mp hj).2).trans (Nat.floor_le (by positivity : 0 ≤ X+Z))
  cases c <;> simp only [offset,orient,Int.cast_neg,Int.cast_natCast] at * <;>
    constructor <;> linarith

theorem edge_in_strip (hx : 0 < X) (hz : 0 < Z) (hΦ : Cutoff Φ 1)
    (hj : j ∈ interval X Z) {t : ℝ}
    (ht : edge ⌊X+Z⌋₊ (line c f (squeezed Φ hx hz) X) j t ≠ 0) :
    offset c X Z ≤ t*X ∧ t*X ≤ offset c X Z + 4*Z := by
  unfold edge at ht
  split at ht
  · exact line_in_strip hx hz hΦ hj ht
  · rw [sub_apply] at ht
    by_cases hw : line c f (squeezed Φ hx hz) X j t = 0
    · obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
      exact line_in_strip (f:=f) hx hz hΦ (j:=j+1) (mem_Ioc.mpr ⟨by omega,by omega⟩)
        (fun hh => ht (by rw [hw,hh,sub_zero]))
    · exact line_in_strip hx hz hΦ hj hw

theorem concentrated_edge (hx : 0 < X) (hz : 0 < Z) (hΦ : Cutoff Φ 1)
    (hj : j ∈ interval X Z) :
    Concentrated (edge ⌊X+Z⌋₊ (line c f (squeezed Φ hx hz) X) j) (Z/X) := by
  intro t y ht hy
  have ha := (edge_in_strip hx hz hΦ hj ht).2
  have hb := (edge_in_strip hx hz hΦ hj hy).1
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hx).mpr (by linarith)

end
end PrimeVariance.IntervalPair
