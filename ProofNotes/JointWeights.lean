module

public import ProofNotes.JointGrid
public import PrimeVariance.Subpower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Arbitrary probability weights on the moduli -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Exceptions
@[expose] public section

open Mixed Vaughan Mixed.Exc Unweighted

variable {X Q P δ ε b ν u v r a B : ℝ} {q : ℕ} {f : ℝ → ℂ}

variable {S : Finset ℕ} {w : ℕ → ℝ}

/-- A finite form of the harmonic loss for weak bounds. -/
theorem sum_from_smallest {A : ℝ}
    (h : ∀ T : Finset ℕ, T ⊆ S → T.Nonempty → ∃ q ∈ T, w q ≤ 1/(T.card*A)) :
    ∑ q ∈ S, w q ≤ (∑ n ∈ Icc 1 S.card, 1/(n:ℝ)) / A := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with hS | hS
    · simp [hS]
    obtain ⟨q,hq,hw⟩ := h S (Subset.rfl) hS
    have hh := ih _ (erase_ssubset hq)
      (fun T hs => h T (hs.trans (erase_subset _ _)))
    have he := card_erase_add_one hq
    have ht : Icc 1 S.card = insert S.card (Icc 1 (S.erase q).card) := by
      ext m
      simp only [mem_insert,mem_Icc]
      omega
    rw [← sum_erase_add S w hq,ht,sum_insert (by simp only [mem_Icc]; omega),add_div,
      add_comm]
    exact add_le_add (hw.trans_eq (by ring)) hh

def supported (S : Finset ℕ) (X : ℝ) : Prop :=
  ∀ q ∈ S, 0 < q ∧ (q:ℝ) ≤ X

theorem supported.size (h : supported S X) (hx : 0 ≤ X) : (S.card:ℝ) ≤ X := by
  have hs : S ⊆ Icc 1 ⌊X⌋₊ := fun q hq =>
    mem_Icc.mpr ⟨(h q hq).1,Nat.le_floor (h q hq).2⟩
  have ht := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at ht
  exact (Nat.cast_le.mpr ht).trans (Nat.floor_le hx)

theorem profile_mono (X u : ℝ) (ha : 0 < a) (hb : a ≤ b) :
    profile X a u ≤ profile X b u := by
  apply min_le_min le_rfl
  linarith [Real.log_le_log ha hb]

/-- An exceptional-set estimate for any proposed width. -/
def budget (p : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℂ) (X ε b : ℝ) :=
  ∀ {B : ℝ}, 0 < B →
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ B/X^b ∧
      ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X → q ∉ E →
        joint f q X (p X B q-ε*Real.log X) 0

def reaches (p : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℂ) (X ε : ℝ) (w : ℕ → ℝ) (q : ℕ) : Prop :=
  ∀ [NeZero q], joint f q X (p X (1/w q) q-ε*Real.log X) 0

theorem use_probability {p : ℝ → ℝ → ℝ → ℝ} (hx : 1 < X)
    (ht : budget p f X ε (b+a))
    (hi : ∀ s : Finset ℕ, supported s X → ∑ n ∈ s, 1/(n:ℝ) ≤ X^a)
    (hmn : ∀ u : ℝ, ∀ {v t : ℝ}, 0 < v → v ≤ t → p X v u ≤ p X t u)
    (hs : supported S X) (hw : ∀ q ∈ S, 0 < w q) :
    ∑ q ∈ S with ¬ reaches p f X ε w q, w q ≤ 1/X^b := by
  have hp := zero_lt_one.trans hx
  let D := {q ∈ S | ¬ reaches p f X ε w q}
  have hd : D ⊆ S := filter_subset _ _
  have hD : supported D X := fun q hq => hs q (hd hq)
  have hc : ∀ T : Finset ℕ, T ⊆ D → T.Nonempty → ∃ q ∈ T, w q ≤ 1/(T.card*X^(b+a)) := by
    intro T hs' hT
    obtain ⟨q,hq,hmax⟩ := T.exists_max_image (fun u => 1/w u) hT
    have hw' := hw q (hd (hs' hq))
    obtain ⟨E,hE,hm⟩ := ht (one_div_pos.mpr hw')
    have hsub : T ⊆ E := by
      intro m hmem
      have hh := hs' hmem
      have hw'' := hw m (hd hh)
      have : NeZero m := ⟨(hD m hh).1.ne'⟩
      by_contra hmo
      apply (mem_filter.mp hh).2
      intro _
      exact smaller_width hx.le (sub_le_sub
        (hmn _ (one_div_pos.mpr hw'') (hmax m hmem)) le_rfl) (hm (hD m hh).2 hmo)
    have hbound := (Nat.cast_le.mpr (card_le_card hsub)).trans hE
    have hn : (0:ℝ) < T.card := Nat.cast_pos.mpr (card_pos.mpr hT)
    refine ⟨q,hq,?_⟩
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity),le_div_iff₀ hw'] at hbound
    rwa [mul_comm (w q)]
  refine (sum_from_smallest hc).trans ?_
  have hsum := hi (Icc 1 D.card) (fun n hn =>
    ⟨(mem_Icc.mp hn).1,(Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (hD.size hp.le)⟩)
  apply (div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ X^(b+a))).trans
  rw [Real.rpow_add hp]
  exact le_of_eq (by field_simp)

theorem use_family {p : ℝ → ℝ → ℝ → ℝ} (ht : budget p f X ε b)
    (hs : supported S X) :
    ∃ E ⊆ S, (E.card:ℝ) ≤ S.card/X^b ∧
      ∀ {q : ℕ} [NeZero q], q ∈ S → q ∉ E →
        joint f q X (p X S.card q-ε*Real.log X) 0 := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst S
    exact ⟨∅,Subset.rfl,by simp,by simp⟩
  obtain ⟨E,hE,hm⟩ := ht (Nat.cast_pos.mpr (card_pos.mpr hS) : (0:ℝ) < S.card)
  refine ⟨S ∩ E,inter_subset_left,(Nat.cast_le.mpr (card_le_card inter_subset_right)).trans hE,?_⟩
  intro q hq h₁ h₂
  exact hm (hs q h₁).2 (fun h' => h₂ (mem_inter.mpr ⟨h₁,h'⟩))

/-- At q the budget parameter becomes the reciprocal of its probability.
Zero weights need no exceptional mass, so we take S to be the support. -/
def meets (f : ℝ → ℂ) (X ε : ℝ) (w : ℕ → ℝ) (q : ℕ) : Prop :=
  ∀ [NeZero q], joint f q X (profile X (1/w q) q-ε*Real.log X) 0

/-- No normalization is required for the exception bound itself. -/
theorem weighted_profile (h : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hb : 0 < b) (he : b < 2*ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ} {w : ℕ → ℝ}, supported S X →
      (∀ q ∈ S, 0 < w q) →
      ∑ q ∈ S with ¬ meets f X ε w q, w q ≤ 1/X^b := by
  let a := (2*ε-b)/2
  have ha : 0 < a := by unfold a; linarith
  have hg : b+a < 2*ε := by unfold a; linarith
  filter_upwards [uniform_profile h hf (add_pos hb ha) hg,harmonic_range ha,
    eventually_gt_atTop (1:ℝ)] with X ht hi hx S w hs hw
  exact use_probability (p := profile) (a := a) (b := b) (ε := ε)
    (f := f) hx ht hi (fun u _ _ h h' => profile_mono _ u h h') hs hw

/-- A fixed family of k moduli is allowed to have at most k/X^b
failures. The factor k can itself vary with X. -/
theorem arbitrary_set (h : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hb : 0 < b) (he : b < 2*ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ}, supported S X →
      ∃ E ⊆ S, (E.card:ℝ) ≤ S.card/X^b ∧
        ∀ {q : ℕ} [NeZero q], q ∈ S → q ∉ E →
          joint f q X (profile X S.card q-ε*Real.log X) 0 := by
  filter_upwards [uniform_profile h hf hb he] with X ht S hs
  exact use_family (p := profile) (f := f) (b := b) (ε := ε) ht hs

end
end PrimeVariance.Exceptions
