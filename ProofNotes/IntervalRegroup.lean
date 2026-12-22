module

public import ProofNotes.IntervalGroups
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Partition the original factors into three subproducts -/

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

variable {L₁ L₂ L₃ : List Factor} {L₀ : List (List Factor)}

theorem small_triple (hc : Capacity T V W₀) (h : WithinBlocks L₀ V)
    (hl : L₀.length ≤ 2) : Triple T V W₀ L₀.flatten := by
  have he : volume [] = 1 := by simp [volume]
  have hv := he.le.trans hc.pos
  rcases L₀ with _|⟨a,_|⟨b,_|⟨c,l⟩⟩⟩
  · exact ⟨[],[],[],by simp,fits_three hc.pos hv hv hv he.ge _ _⟩
  · exact ⟨a,[],[],by simp,fits_three hc.pos (h a (by simp)).2 hv hv he.ge _ _⟩
  · exact ⟨a,b,[],by simp,
      fits_three hc.pos (h a (by simp)).2 (h b (by simp)).2 hv he.ge _ _⟩
  · simp at hl

theorem WithinBlocks.merge (h : WithinBlocks (L₁::L₂::L₀) V)
    (hm : volume L₁ * volume L₂ ≤ V) : WithinBlocks ((L₁++L₂)::L₀) V := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · rw [volume_append]
    exact ⟨one_le_mul_of_one_le_of_one_le (h L₁ (by simp)).1 (h L₂ (by simp)).1,hm⟩
  · exact h.rest.rest a ha

theorem split_blocks (hc : Capacity T V W₀) (h : WithinBlocks L₀ V)
    (hu : volume L₀.flatten ≤ T) : Triple T V W₀ L₀.flatten := by
  suffices hh : ∀ n : ℕ, ∀ L : List (List Factor), L.length ≤ n → WithinBlocks L V →
      volume L.flatten ≤ T → Triple T V W₀ L.flatten from hh _ _ le_rfl h hu
  intro n
  induction n with
  | zero => exact fun _ hl hh _ => small_triple hc hh (by omega)
  | succ n ih =>
    intro H hlen hH hv
    obtain ⟨L,hp,ho⟩ := sort_blocks H
    have hh : WithinBlocks L V := fun a hm => hH a (hp.mem_iff.mp hm)
    have hl := hp.length_eq.le.trans hlen
    have ht := (volume_perm hp.flatten).le.trans hv
    refine Triple.change ?_ hp.flatten
    rcases L with _|⟨a,_|⟨b,_|⟨c,G'⟩⟩⟩
    · exact small_triple hc hh (by simp)
    · exact small_triple hc hh (by simp)
    · exact small_triple hc hh (by simp)
    by_cases hm : volume a*volume b ≤ V
    · have he : (a::b::c::G').flatten = ((a++b)::c::G').flatten := by
        simp only [List.flatten_cons,List.append_assoc]
      rw [he] at ht ⊢
      exact ih _ (by simp only [List.length_cons] at hl ⊢; omega) (hh.merge hm) ht
    have hi := lt_of_not_ge hm
    rcases G' with _|⟨d,_|⟨e,_|⟨f,G'⟩⟩⟩
    · exact ⟨a,b,c,by simp,fits_three hc.pos (hh a (by simp)).2 (hh b (by simp)).2
        (hh c (by simp)).2 (hh c (by simp)).1 _ _⟩
    · exact four_blocks hc hh ho ht
    · exact five_blocks hc hh ho hi ht
    · exact (six_blocks hc hh ho hi ht).elim

/-- All factors are retained, also when the subproduct degree exceeds
the limit used in the untwisted grouping argument. -/
theorem regroup_box (hc : Capacity (H^5) V W₀) (hg : ProductBox G₁ H T K)
    (h : ∀ p ∈ G₁, p.scale ≤ V) : Triple (H^5) V W₀ G₁ := by
  have he (l : List Factor) : (l.map fun p => [p]).flatten = l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  have ha : WithinBlocks (G₁.map fun p => [p]) V := by
    intro l hl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    simpa [volume] using And.intro (hg.valid a ha).one (h a ha)
  exact (he G₁) ▸ split_blocks hc ha (by rw [he]; exact hg.vol)

end
end PrimeVariance.IntervalPair
