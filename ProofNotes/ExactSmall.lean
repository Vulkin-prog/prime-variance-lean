module

public import ProofNotes.RowSquare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing finitely many local factors by exact inclusion and exclusion -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

variable {f : ℕ → ℝ} {ι : Type*} {S : Finset ι} {P : ι → Finset ℕ} {g : ι → ℝ}

def survival (f : ℕ → ℝ) (s : Finset ℕ) := ∏ p ∈ s, (1 - (f p)⁻¹)

def remaining (S : Finset ι) (P : ι → Finset ℕ) (s : Finset ℕ) :=
  S.filter (fun x => Disjoint s (P x))

theorem survival_nonneg (hf : localBounds f u) (hs : s ⊆ u) : 0 ≤ survival f s :=
  prod_nonneg fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ (hf p (hs hp)).1)

theorem one_less (S : Finset ι) (P : ι → Finset ℕ) (g : ι → ℝ) (v s : Finset ℕ)
    (p : ℕ) :
    observed (remaining S P (insert p v)) P g s =
      observed (remaining S P v) P g s - observed (remaining S P v) P g (insert p s) := by
  simp only [observed,remaining,sum_filter,← sum_sub_distrib,disjoint_insert_left,
    insert_subset_iff]
  refine sum_congr rfl fun x _ => ?_
  by_cases hm : p ∈ P x <;> by_cases hd : Disjoint v (P x) <;> simp [hm,hd]

theorem excluded_levels (h : controlled S P g u f D E)
    (hv : v ⊆ u) (hs : s ⊆ u) (hd : Disjoint v s) :
    |observed (remaining S P v) P g s - D*survival f v*productLaw f s| ≤
      2^v.card*E := by
  induction v using Finset.induction_on generalizing s with
  | empty => simpa [remaining,survival] using h s hs
  | @insert p v hp ih =>
    obtain ⟨hu,hv⟩ := insert_subset_iff.mp hv
    obtain ⟨hn,hd⟩ := disjoint_insert_left.mp hd
    have h₀ := ih hv hs hd
    have h₁ := ih hv (insert_subset hu hs) (disjoint_insert_right.mpr ⟨hp,hd⟩)
    have he : productLaw f (insert p s) = (f p)⁻¹ * productLaw f s :=
      prod_insert hn
    have hj : survival f (insert p v) = (1-(f p)⁻¹)*survival f v := prod_insert hp
    rw [he,abs_le] at h₁
    rw [abs_le] at h₀
    rw [one_less,hj,card_insert_of_notMem hp,pow_succ,abs_le]
    constructor <;> linarith

theorem remaining_levels (h : controlled S P g u f D E) (hv : v ⊆ u) :
    controlled (remaining S P v) P g (u \ v) f (D*survival f v) (2^v.card*E) := by
  intro s hs
  exact excluded_levels h hv (hs.trans sdiff_subset)
    (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (hs h₂)).2 h₁)

theorem finite_sifting {T : Finset ι} (ht : T ⊆ S) (hp : ∀ x ∈ T, P x = ∅)
    (hg : ∀ x ∈ S, 0 ≤ g x) (hu : primeSet u) (hf : localBounds f u) (hd : 0 ≤ D) (he : 0 ≤ E)
    (h : controlled S P g u f D E) (hR : 0 ≤ R) (hv : v ⊆ u) :
    let G := Pairs.mass 0 (u \ v) R
    (∑ x ∈ T, g x)*G^2 ≤ D*survival f v*G + (R*Real.exp 2)^2*(2^v.card*E) := by
  have hh : T ⊆ remaining S P v := by
    intro x hx
    exact mem_filter.mpr ⟨ht hx,by simp [hp x hx]⟩
  have hi : localBounds f (u \ v) := fun p h => hf p (sdiff_subset h)
  exact sift_quadratic hh hp (fun x hx => hg x (mem_filter.mp hx).1)
    (subprimes hu sdiff_subset) hi (mul_nonneg hd (survival_nonneg hf hv))
    (by positivity) (remaining_levels h hv) hR

end
end PrimeVariance.ConductorSieve
