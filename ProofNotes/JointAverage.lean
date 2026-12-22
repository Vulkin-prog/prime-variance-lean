module

public import ProofNotes.JointWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A lower bound averaged with arbitrary probabilities on individual moduli -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Exceptions
@[expose] public section

open Mixed Vaughan Mixed.Exc Unweighted

variable {X Q P δ ε b ν u v r a B : ℝ} {q : ℕ} {f : ℝ → ℂ}

variable {S : Finset ℕ} {w M : ℕ → ℝ}

/-- The expected width before subtracting the error. -/
def expected (X : ℝ) (S : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ q ∈ S, w q * profile X (1/w q) q

theorem profile_penalty (hx : 0 < X) (hq : 0 < Q) (ha : 0 < a) :
    profile X (1/a) Q = Real.log Q - Real.log X/2 -
      max 0 (Real.log (X*a/Q))/2 := by
  rw [profile,Real.log_div (by positivity) hq.ne',Real.log_mul hx.ne' ha.ne',
    one_div,Real.log_inv]
  rcases le_total 0 (Real.log X + Real.log a - Real.log Q) with h | h
  · rw [max_eq_right h,min_eq_right (by linarith :
      (3*Real.log Q + -Real.log a)/2-Real.log X ≤ Real.log Q-Real.log X/2)]
    ring
  · rw [max_eq_left h,min_eq_left (by linarith :
      Real.log Q-Real.log X/2 ≤ (3*Real.log Q + -Real.log a)/2-Real.log X)]
    ring

/-- This includes the von Mangoldt and prime logarithmic variances, the count variance
multiplied by log²X and the primitive versions on admissible support.
The choice of statistic can depend on the modulus. -/
def statistic (f : ℝ → ℂ) (X : ℝ) (S : Finset ℕ) (M : ℕ → ℝ) :=
  ∀ q ∈ S, ∀ [NeZero q], ∀ u : ℝ, joint f q X u 0 → X*u ≤ M q

/-- A bound for the intersection of several statistics gives the same
bound for their minimum even with probabilities depending on the data. -/
theorem use_mean {p : ℝ → ℝ → ℝ → ℝ}
    (hx : 1 < X) (he : 0 < ε)
    (ht : ∑ q ∈ S with ¬ reaches p f X (ε/2) w q, w q ≤ ε/2)
    (hub : ∀ q ∈ S, p X (1/w q) q ≤ Real.log X)
    (hs : supported S X) (hw : ∀ q ∈ S, 0 < w q) (hmass : (∑ q ∈ S, w q) = 1)
    (hM : statistic f X S M) :
    X * ((∑ q ∈ S, w q * p X (1/w q) q)-ε*Real.log X) ≤ ∑ q ∈ S, w q * M q := by
  let a := ε/2
  have ha' : 0 < a := half_pos he
  have hp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  let d := fun q => if ¬ reaches p f X a w q then w q else 0
  have hd : ∑ q ∈ S, d q ≤ a := by
    rw [sum_filter] at ht
    exact ht
  have hu : ∀ q ∈ S, w q * (X*(p X (1/w q) q-a*Real.log X)) ≤
      w q * M q + d q * (X*Real.log X) := by
    intro q hq
    have hq' := (hs q hq).1
    have : NeZero q := ⟨hq'.ne'⟩
    by_cases hm : reaches p f X a w q
    · simp only [d,hm,not_true_eq_false,ite_false,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (hM q hq _ (show joint f q X _ 0 from hm)) (hw _ hq).le
    · have hnn := hM q hq 0 (zero_bound f q X)
      rw [mul_zero] at hnn
      have hpr : p X (1/w q) q-a*Real.log X ≤ Real.log X := by
        exact (sub_le_self _ (mul_nonneg ha'.le hl.le)).trans (hub q hq)
      simp only [d,hm,not_false_eq_true,ite_true]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpr hp.le)
        (hw _ hq).le).trans (le_add_of_nonneg_left (mul_nonneg (hw _ hq).le hnn))
  have hs' := sum_le_sum hu
  simp only [mul_sub,← mul_assoc, mul_right_comm (w _) X] at hs'
  simp only [sum_sub_distrib,sum_add_distrib,← sum_mul,hmass] at hs'
  have hd' := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ X*Real.log X)
  unfold a at *
  linarith

theorem mean_estimate (h : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ} {w M : ℕ → ℝ}, supported S X →
      (∀ q ∈ S, 0 < w q) → (∑ q ∈ S, w q) = 1 → statistic f X S M →
      X * (expected X S w-ε*Real.log X) ≤ ∑ q ∈ S, w q * M q := by
  let a := ε/2
  have ha := half_pos he
  filter_upwards [weighted_profile h hf ha (by linarith : ε/2 < 2*(ε/2)),
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop (1/a)),eventually_gt_atTop (1:ℝ)]
    with X ht hi hx S w M hs hw hmass hM
  have hl := Real.log_pos hx
  have ha' : 0 < a := ha
  have hh : 1/X^a ≤ a := by
    rwa [div_le_iff₀ (by positivity),mul_comm,← div_le_iff₀ ha']
  have hh' := (ht hs hw).trans hh
  refine use_mean (p := profile) hx he hh' ?_ hs hw hmass hM
  intro q hq
  apply le_trans (min_le_left _ _)
  linarith [Real.log_le_log (Nat.cast_pos.mpr (hs q hq).1) (hs q hq).2]

/-- Compare all three conventions after putting them on the same scale. -/
def least_class (X : ℝ) (q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    have : NeZero q := ⟨h⟩
    min (V q X) (min (variance q (primes X) logWeight) (countVariance q X*(Real.log X)^2))

def least_family (X : ℝ) (q : ℕ) (σ : Sign) : ℝ :=
  min (mean q σ (fun χ => ‖A X χ‖^2))
    (min (mean q σ (fun χ => ‖twist (primes X) logWeight χ‖^2))
      (mean q σ (fun χ => ‖∑ p ∈ primes X, χ p‖^2)*(Real.log X)^2))

/-- The weaker of all the estimates available at q, chosen after q is known. -/
def least (X : ℝ) (q : ℕ) :=
  if q%4 = 2 then least_class X q else
    min (least_class X q) (min (least_family X q .even) (least_family X q .odd))

theorem count_scale (hx : 1 < X) (h : X/Real.log X * (u/Real.log X) ≤ v) :
    X*u ≤ v*(Real.log X)^2 := by
  have hp := Real.log_pos hx
  rw [← div_le_iff₀ (by positivity : 0 < (Real.log X)^2)]
  rwa [div_mul_div_comm,← pow_two] at h

theorem least_statistic (f : ℝ → ℂ) (S : Finset ℕ) (hx : 1 < X) :
    statistic f X S (least X) := by
  intro q _ hq u h
  have hh := h.1
  rw [zero_mul,sub_zero] at hh
  obtain ⟨hψ,hθ,hπ,hp⟩ := hh
  have hc : X*u ≤ least_class X q := by
    rw [least_class,dite_eq_right hq.out]
    exact le_min hψ (le_min hθ (count_scale hx hπ))
  unfold least
  split_ifs with h4
  · exact hc
  · have hf : ∀ σ, X*u ≤ least_family X q σ := by
      intro σ
      obtain ⟨hs,ht,hr⟩ := hp h4 σ
      exact le_min hs (le_min ht (count_scale hx hr))
    exact le_min hc (le_min (hf _) (hf _))

theorem average_minimum (h : UniformTwists) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ} {w : ℕ → ℝ}, supported S X →
      (∀ q ∈ S, 0 < w q) → (∑ q ∈ S, w q) = 1 →
      X * (expected X S w-ε*Real.log X) ≤ ∑ q ∈ S, w q * least X q := by
  filter_upwards [mean_estimate h unitCut_bv he,eventually_gt_atTop (1:ℝ)]
    with X ht hx S w hs hw hm
  exact ht hs hw hm (least_statistic _ S hx)

theorem use_uniform {p : ℝ → ℝ → ℝ → ℝ}
    (ht : ∀ {w : ℕ → ℝ}, (∀ q ∈ S, 0 < w q) → (∑ q ∈ S, w q) = 1 →
      X * ((∑ q ∈ S, w q * p X (1/w q) q)-ε*Real.log X) ≤ ∑ q ∈ S, w q * least X q) :
    X * ((∑ q ∈ S, p X S.card q) - S.card * (ε*Real.log X)) ≤ ∑ q ∈ S, least X q := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  have hk : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr hS)
  have hh := ht (w := fun _ => 1/(S.card:ℝ)) (fun _ _ => by positivity)
    (by rw [sum_const,nsmul_eq_mul]; field_simp)
  simp only [one_div,inv_inv,← mul_sum] at hh
  field_simp at hh
  convert hh using 1
  ring

/-- No equidistribution or spacing assumption on S is used. -/
theorem arbitrary_average (h : UniformTwists) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ}, supported S X →
      X * ((∑ q ∈ S, profile X S.card q) - S.card * (ε*Real.log X)) ≤ ∑ q ∈ S, least X q := by
  filter_upwards [average_minimum h he] with X ht S hs
  exact use_uniform (p := profile) (fun hw hm => ht hs hw hm)

/-- A useful form for sets of size at least X^r, with q at least X^a.
The transition r = 1-a can occur inside the admissible region. -/
theorem subset_width (hx : 1 < X) (hq : X^a ≤ Q) (hB : X^r ≤ B) :
    min (a-1/2) ((3*a+r)/2-1)*Real.log X ≤ profile X B Q := by
  have hp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hu := Real.log_le_log (by positivity) hq
  have hv := Real.log_le_log (by positivity) hB
  rw [Real.log_rpow hp] at hu hv
  apply le_min
  · have hh := mul_le_mul_of_nonneg_right
      (min_le_left (a-1/2) ((3*a+r)/2-1)) hl.le
    linarith
  · have hh := mul_le_mul_of_nonneg_right
      (min_le_right (a-1/2) ((3*a+r)/2-1)) hl.le
    linarith

theorem sparse_average (h : UniformTwists) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {S : Finset ℕ} {a r : ℝ}, X^r ≤ (S.card:ℝ) →
      (∀ q ∈ S, X^a ≤ (q:ℝ) ∧ (q:ℝ) ≤ X) →
      S.card * (X*Real.log X) * (min (a-1/2) ((3*a+r)/2-1)-ε) ≤ ∑ q ∈ S, least X q := by
  filter_upwards [arbitrary_average h he,eventually_gt_atTop (1:ℝ)] with X ht hx S a r hB hQ
  have hp := zero_lt_one.trans hx
  have hs : supported S X := fun q hq =>
    ⟨Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) (hQ q hq).1),(hQ q hq).2⟩
  apply le_trans _ (ht hs)
  have hc := sum_le_sum (s := S) (fun q hq => subset_width hx (hQ q hq).1 hB)
  rw [sum_const,nsmul_eq_mul] at hc
  linarith [mul_le_mul_of_nonneg_left hc hp.le]

end
end PrimeVariance.Exceptions
