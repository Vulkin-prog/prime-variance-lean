module

public import ProofNotes.SieveProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averages on sparse sets from elementary sieve estimates and the ordinary PNT -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Exceptions.Direct
@[expose] public section

open Mixed Vaughan Mixed.Exc Unweighted Sift

variable {X Q P δ ε b ν u v r a B : ℝ} {q : ℕ} {f : ℝ → ℂ}

variable {η L R t : ℝ}

theorem probability_average (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ} {w : ℕ → ℝ}, supported S X →
      (∀ q ∈ S, 0 < w q) → (∑ q ∈ S, w q) = 1 →
      X * ((∑ q ∈ S, w q * directProfile X (1/w q) q)-ε*Real.log X) ≤
        ∑ q ∈ S, w q * least X q := by
  have ha : 0 < ε/4 := by linarith
  filter_upwards [probability_exceptions unitCut_bv ha (by linarith : ε/4 < ε/2),
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop (1/(ε/2))),eventually_gt_atTop (1:ℝ)]
    with X ht hi hx S w hs hw hmass
  have hp := zero_lt_one.trans hx
  have hh : 1/X^(ε/4) ≤ ε/2 := by
    rwa [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ (half_pos he)]
  refine use_mean (p := directProfile) hx he ((ht hs hw).trans hh) ?_
    hs hw hmass (least_statistic _ S hx)
  intro q hq
  exact (level_le _ (Real.log_le_log (Nat.cast_pos.mpr (hs q hq).1) (hs q hq).2)).trans
    (by linarith [Real.log_pos hx])

theorem subset_average (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ}, supported S X →
      X * ((∑ q ∈ S, directProfile X S.card q) - S.card * (ε*Real.log X)) ≤
        ∑ q ∈ S, least X q := by
  filter_upwards [probability_average he] with X ht S hs
  exact use_uniform (p := directProfile) (fun hw hm => ht hs hw hm)

theorem level_scale (hL : 0 ≤ L) (a r : ℝ) :
    level 1 r a * L = level L (r*L) (a*L) := by
  simp only [level,cutoff,max_mul_of_nonneg _ _ hL,min_mul_of_nonneg _ _ hL,sub_mul,add_mul]
  congr 1
  · ring
  · rw [one_mul]
    congr 2
    · congr 1
      · ring
      · congr 1
        congr 1 <;> ring

theorem power_level (hx : 1 < X) (hq : X^a ≤ Q) (hB : X^r ≤ B) :
    level 1 r a * Real.log X ≤ directProfile X B Q := by
  have hp := zero_lt_one.trans hx
  have hu := Real.log_le_log (by positivity) hq
  have hv := Real.log_le_log (by positivity) hB
  rw [Real.log_rpow hp] at hu hv
  rw [level_scale (Real.log_nonneg hx.le)]
  exact level_mono _ hu hv

theorem power_average (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ} {a r : ℝ}, X^r ≤ (S.card:ℝ) →
      (∀ q ∈ S, X^a ≤ (q:ℝ) ∧ (q:ℝ) ≤ X) →
      S.card * (X*Real.log X) * (level 1 r a-ε) ≤ ∑ q ∈ S, least X q := by
  filter_upwards [subset_average he,eventually_gt_atTop (1:ℝ)] with X ht hx S a r hB hQ
  have hp := zero_lt_one.trans hx
  have hs : supported S X := fun q hq =>
    ⟨Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (hQ q hq).1),(hQ q hq).2⟩
  apply le_trans _ (ht hs)
  have hc := sum_le_sum (s := S) (fun q hq => power_level hx (hQ q hq).1 hB)
  rw [sum_const,nsmul_eq_mul] at hc
  linarith [mul_le_mul_of_nonneg_left hc hp.le]

theorem power_exceptions (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hb : 0 < b) (he : b < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ} {a r : ℝ}, X^r ≤ (S.card:ℝ) →
      (∀ q ∈ S, X^a ≤ (q:ℝ) ∧ (q:ℝ) ≤ X) →
      ∃ E ⊆ S, (E.card:ℝ) ≤ S.card/X^b ∧
        ∀ {q : ℕ} [NeZero q], q ∈ S → q ∉ E →
          joint f q X ((level 1 r a-ε)*Real.log X) 0 := by
  filter_upwards [subset_exceptions hf hb he,eventually_gt_atTop (1:ℝ)]
    with X ht hx S a r hB hQ
  have hp := zero_lt_one.trans hx
  have hs : supported S X := fun q hq =>
    ⟨Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (hQ q hq).1),(hQ q hq).2⟩
  obtain ⟨E,hE,hc,hm⟩ := ht hs
  refine ⟨E,hE,hc,?_⟩
  intro q hq h₁ h₂
  rw [sub_mul]
  exact smaller_width hx.le (sub_le_sub (power_level hx (hQ q h₁).1 hB) le_rfl) (hm h₁ h₂)

/-- Once the set contains √X moduli this recovers the coefficient
a − 1/2 of the argument using square-root cancellation. -/
theorem full_rate (ha : a ≤ 1) (hr : 1/2 ≤ r) :
    level 1 r a = a - 1/2 := by
  have h : cutoff 1 r = 1/2 := min_eq_left (hr.trans (le_max_left _ _))
  rw [level,h,max_eq_right (by linarith : 3*a/2-1 ≤ a+1/2-1)]
  ring

theorem comparison (ha : 1/2 ≤ a) (hu : a ≤ 1) (hr : 0 ≤ r) :
    level 1 r a ≤ min (a-1/2) ((3*a+r)/2-1) := by
  have hl : cutoff 1 r ≤ 1/2 := min_le_left _ _
  have hh : cutoff 1 r ≤ (a+r)/2 := by
    rcases le_total (1/2:ℝ) r with h | h
    · linarith
    · unfold cutoff
      apply le_trans (min_le_right _ _)
      exact max_le (by linarith) ((min_le_left _ _).trans (by linarith))
  unfold level
  rw [max_le_iff,le_min_iff,le_min_iff]
  exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩

theorem special_values :
    cutoff 1 (3/10) = 3/8 ∧ level 1 (3/10) (13/20) = 1/40 ∧
    level 1 (1/5) (2/3) = 1/60 ∧
    min (13/20-1/2 : ℝ) ((3*(13/20)+3/10)/2-1) = 1/8 := by
  norm_num [level,cutoff,max_def,min_def]

end
end PrimeVariance.Exceptions.Direct
