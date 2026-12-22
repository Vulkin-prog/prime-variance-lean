module

public import ProofNotes.SieveWidth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A direct estimate uniform in the size budget and the modulus -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Exceptions.Direct
@[expose] public section

open Mixed Vaughan Mixed.Exc Unweighted Sift

variable {X Q P δ ε b ν u v r a B : ℝ} {q : ℕ} {f : ℝ → ℂ}

variable {η L R t : ℝ}

/-- The individual bound and the inverse of the exceptional-set estimate. -/
def level (L R t : ℝ) :=
  max (3*t/2-L) (t+cutoff L R-L)

def directProfile (X B Q : ℝ) := level (Real.log X) (Real.log B) (Real.log Q)

theorem level_le (R : ℝ) (ht : t ≤ L) : level L R t ≤ L/2 := by
  have hh : cutoff L R ≤ L/2 := min_le_left _ _
  exact max_le (by linarith) (by linarith)

theorem level_mono (L : ℝ) (h : u ≤ v) (hr : a ≤ b) :
    level L a u ≤ level L b v :=
  max_le_max (by linarith) (sub_le_sub (add_le_add h (cutoff_mono _ hr)) le_rfl)

theorem direct_mono (X u : ℝ) (ha : 0 < a) (hb : a ≤ b) :
    directProfile X a u ≤ directProfile X b u :=
  level_mono _ le_rfl (Real.log_le_log ha hb)

theorem move_level (B : ℝ) (ha : 0 < a) (hx : 1 ≤ X)
    (hu : Real.log u ≤ Real.log v + a*Real.log X) :
    directProfile X B u - ε*Real.log X ≤ directProfile X B v - (ε-2*a)*Real.log X := by
  have hn := mul_nonneg ha.le (Real.log_nonneg hx)
  unfold directProfile level
  rw [sub_le_iff_le_add]
  apply max_le
  · linarith [le_max_left (3*Real.log v/2 - Real.log X)
      (Real.log v + cutoff (Real.log X) (Real.log B) - Real.log X)]
  · linarith [le_max_right (3*Real.log v/2 - Real.log X)
      (Real.log v + cutoff (Real.log X) (Real.log B) - Real.log X)]

theorem full_individual (hf : BoundedVariationOn f (Set.Icc 0 2)) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X →
      joint f q X (3*Real.log q/2-Real.log X-ε*Real.log X) 0 := by
  obtain ⟨η,hη,hr⟩ := normalize f he
  filter_upwards [individual hf (half_pos he) hη,eventually_gt_atTop (1:ℝ)] with X hi hx q hq hu
  have hp := zero_lt_one.trans hx
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  by_cases hh : X^(2/3+ε/2) ≤ (q:ℝ)
  · have hh' := hr hx.le (hi hh hu)
    rw [Real.log_div (by positivity) hp.ne',Real.log_rpow hq'] at hh'
    convert hh' using 1
    ring
  · rw [← Real.log_le_log_iff (by positivity) hq',Real.log_rpow hp] at hh
    exact smaller_width hx.le (by linarith [mul_nonneg he.le (Real.log_nonneg hx.le)])
      (zero_bound f q X)

theorem direct_at_point (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hb : 0 < b) (he : b < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q B : ℝ}, 0 < Q → Q ≤ X → 0 < B →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ B/X^b ∧
        ∀ {q : ℕ} [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          joint f q X (directProfile X B Q-ε*Real.log X) 0 := by
  filter_upwards [squeeze hf hb he,full_individual hf (hb.trans he),
    eventually_ge_atTop (1:ℝ)] with X ht hi hx Q B hq hu hB
  have hn := zero_lt_one.trans_le hx
  let P := Real.exp (cutoff (Real.log X) (Real.log B))
  have hp : 0 < P := Real.exp_pos _
  have hh : Real.log P = cutoff (Real.log X) (Real.log B) := Real.log_exp _
  obtain ⟨E,hE,hm⟩ := ht hq hu hp hB hh.le
  refine ⟨E,hE,?_⟩
  intro q hq₀ h₁ h₂ ho
  unfold directProfile level
  rcases max_choice (3*Real.log Q/2 - Real.log X)
    (Real.log Q + cutoff (Real.log X) (Real.log B) - Real.log X) with h | h <;> rw [h]
  · exact smaller_width hx (by linarith [Real.log_le_log hq h₁]) (hi h₂)
  · have hq' := hm h₁ h₂ ho
    rwa [Real.log_div (by positivity) hn.ne',Real.log_mul hp.ne' hq.ne',hh,add_comm
      (cutoff _ _) (Real.log Q)] at hq'

/-- The price of selecting one set for all moduli in [1,X] is absorbed
by an arbitrarily small reduction in the exponent. The threshold in X
is independent even of the positive real parameter B. -/
theorem direct_bound (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hb : 0 < b) (he : b < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {B : ℝ}, 0 < B →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ B/X^b ∧
        ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X → q ∉ E →
          joint f q X (directProfile X B q-ε*Real.log X) 0 := by
  let a := (ε-b)/8
  have ha : 0 < a := by unfold a; linarith
  have hg : b+a < ε-2*a := by unfold a; linarith
  filter_upwards [direct_at_point hf (add_pos hb ha) hg,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop ((grid a).card:ℝ))]
    with X ht hx hk B hB
  exact use_grid (p := directProfile) hx ha hB hk (fun h => move_level B ha hx.le h)
    (fun hq hq' => ht hq hq' hB)

/-- No normalization is required for the exception bound itself. -/
theorem probability_exceptions (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hb : 0 < b) (he : b < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ} {w : ℕ → ℝ}, supported S X →
      (∀ q ∈ S, 0 < w q) →
      ∑ q ∈ S with ¬ reaches directProfile f X ε w q, w q ≤ 1/X^b := by
  let a := (ε-b)/2
  have ha : 0 < a := by unfold a; linarith
  have hg : b+a < ε := by unfold a; linarith
  filter_upwards [direct_bound hf (add_pos hb ha) hg,harmonic_range ha,
    eventually_gt_atTop (1:ℝ)] with X ht hi hx S w hs hw
  exact use_probability (p := directProfile) (a := a) (b := b) (ε := ε)
    (f := f) hx ht hi (fun u _ _ h h' => direct_mono _ u h h') hs hw

/-- A fixed family of k moduli is allowed to have at most k/X^b
failures. The factor k can itself vary with X. -/
theorem subset_exceptions (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hb : 0 < b) (he : b < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ}, supported S X →
      ∃ E ⊆ S, (E.card:ℝ) ≤ S.card/X^b ∧
        ∀ {q : ℕ} [NeZero q], q ∈ S → q ∉ E →
          joint f q X (directProfile X S.card q-ε*Real.log X) 0 := by
  filter_upwards [direct_bound hf hb he] with X ht S hs
  exact use_family (p := directProfile) (f := f) (b := b) (ε := ε) ht hs

end
end PrimeVariance.Exceptions.Direct
