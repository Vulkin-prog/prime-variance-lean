module

public import ProofNotes.PairSize
public import ProofNotes.PairFamilies
public import ProofNotes.PrimeNumbers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transition at the upper end of the range of moduli -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Pairs
@[expose] public section

open Unweighted

variable {X Y α δ ε η C : ℝ} {q p : ℕ}

/-- The diagonal alone gives this estimate for any nonnegative weights. -/
theorem by_diagonal (q : ℕ) [NeZero q] (s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n ∈ s, 0 ≤ w n) :
    unitMass q s (fun n => w n ^ 2) - unitMass q s w ^ 2 / q.totient ≤ variance q s w := by
  rw [variance_eq,triangle]
  refine sub_le_sub (le_add_of_nonneg_right ?_) le_rfl
  refine mul_nonneg (by norm_num) (sum_nonneg fun n hn => sum_nonneg fun m hm => ?_)
  unfold kernel
  split_ifs
  · exact mul_nonneg (hw n hn) (hw m (mem_filter.mp hm).1)
  · exact le_rfl

def scaled (q : ℕ) (X : ℝ) : ℝ := ((reduced q X).card:ℝ) * Real.log X

theorem weighted_le (q : ℕ) (hx : 0 ≤ X) : weighted q X ≤ scaled q X := by
  unfold weighted scaled
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  have h := (in_initial hx p).mp (mem_filter.mp (reduced_sub q X hp)).1
  exact Real.log_le_log (by exact_mod_cast h.1) h.2

theorem scaled_upper (q : ℕ) (hx : 1 < X) :
    scaled q X ≤ Chebyshev.psi X + (∑ n ∈ initial X, Λ n * (ratio X n - 1)) + 4 * √X := by
  let e (n : ℕ) := if n ∈ initial (X^(1/4:ℝ)) then Real.log X else 0
  have he (n : ℕ) : 0 ≤ e n := by
    unfold e
    split_ifs
    · exact (Real.log_pos hx).le
    · exact le_rfl
  have hh : reduced q X ⊆ initial X := (reduced_sub q X).trans (filter_subset _ _)
  have hc : scaled q X ≤ ∑ n ∈ initial X, (Λ n * ratio X n + e n) := by
    unfold scaled
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hh (fun n _ _ =>
      add_nonneg (mul_nonneg vonMangoldt_nonneg (ratio_pos hx n).le) (he n)))
    refine sum_le_sum fun p hp => ?_
    have hl := (abs_le.mp (error_prime hx (reduced_prime hp))).1
    change -e p ≤ _ at hl
    linarith
  rw [sum_add_distrib] at hc
  have ht : (∑ n ∈ initial X, Λ n * (ratio X n - 1)) =
      (∑ n ∈ initial X, Λ n * ratio X n) - Chebyshev.psi X := by
    simp only [mul_sub,mul_one,sum_sub_distrib,initial_psi]
  have hs : (∑ n ∈ initial X, e n) ≤ 4 * √X := tiny_primes hx
  rw [ht]
  linarith

theorem scaled_main (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, scaled q X ≤ (1+ε)*X := by
  have hu : 0 < ε/3 := by positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),weighted_small hu,
    small_power (t := 1/2) (B := 4) (by norm_num) hu,
    Chebyshev.tendsto_psi_div_atTop.eventually_le_const (show 1 < 1+ε/3 by linarith)]
    with X hx hw hs hp q
  rw [← Real.sqrt_eq_rpow] at hs
  have hp := (div_le_iff₀ (zero_lt_one.trans hx)).mp hp
  linarith [scaled_upper q hx]

/-- Lower bound at the scale of the paper. All three comparisons use
the actual empirical mean and have the same right hand side. -/
def common (q : ℕ) [NeZero q] (X T : ℝ) : Prop :=
  T ≤ V q X ∧ T ≤ variance q (primes X) logWeight ∧
  T ≤ countVariance q X * Real.log X ^ 2

theorem down [NeZero q] {T U : ℝ} (h : common q X T) (hu : U ≤ T) : common q X U :=
  ⟨hu.trans h.1,hu.trans h.2.1,hu.trans h.2.2⟩

theorem counts_positive (q : ℕ) [NeZero q] (X : ℝ) :
    scaled q X * Real.log X - scaled q X ^ 2 / q.totient ≤
      countVariance q X * Real.log X ^ 2 := by
  have hh := by_diagonal q (primes X) ones (by intros; exact zero_le_one)
  simp only [unitMass,ones,one_pow,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hh
  rw [← variance_eq_count]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
  unfold scaled reduced
  apply le_of_eq
  ring

theorem common_diagonal (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X →
      common q X ((1-ε)*X*Real.log X - ((1+ε)*X)^2 / q.totient) := by
  filter_upwards [main_terms he,log_cost (show 0 < ε/4 by positivity),
    scaled_main he,eventually_ge_atTop (1:ℝ)]
    with X h hl hs hx q hq hu
  have hp := NeZero.pos q
  have hx' := zero_le_one.trans hx
  obtain ⟨hl,hr,hd,_⟩ := h (Real.log_le_log (by positivity) hu |>.trans hl)
  have hc : 0 ≤ weighted q X := sum_nonneg fun p h =>
    Real.log_nonneg (by exact_mod_cast (reduced_prime h).one_le)
  have ha := (mass_sandwich q X).1
  have hb := weighted_le q hx'
  have hψ := hc.trans ha
  have hπ := hc.trans hb
  refine ⟨le_trans ?_ (diagonal_lower (q := q) hx'),?_,le_trans ?_ (counts_positive q X)⟩
  · exact sub_le_sub (hd.trans (diagonal_sandwich q hx').1) (by gcongr)
  · have hh := by_diagonal q (primes X) logWeight (fun p h =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp h).2.one_le))
    simp only [unitMass,← sum_filter] at hh
    change primeSquare q X - weighted q X ^ 2 / q.totient ≤ _ at hh
    have hu := ha.trans hr
    exact le_trans (sub_le_sub hd (by gcongr)) hh
  · have hl := mul_le_mul_of_nonneg_right (hl.trans hb) (Real.log_nonneg hx)
    have hu := hs q
    exact sub_le_sub hl (by gcongr)

/-- The factor q/φ(q) is smaller than every positive power of log X,
uniformly for q ≤ X. -/
theorem totient_saving (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X →
      (q:ℝ) / q.totient ≤ ε * (Real.log X)^δ := by
  obtain ⟨C,hC,h⟩ := totient_bound
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    Real.tendsto_log_atTop.eventually ((isLittleO_log_rpow_atTop hd).def
      (show 0 < ε/8 by positivity)),
    Real.tendsto_log_atTop.eventually ((tendsto_rpow_atTop hd).eventually
      (eventually_ge_atTop (C/(ε/2))))]
    with X hx hl hc q hq hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)] at hl
  have hh := (div_le_iff₀ (half_pos he)).mp hc
  refine le_trans (h hx hu) ?_
  linarith

theorem centre_saving (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], X ≤ q*(Real.log X)^(1-δ) →
      (q:ℝ) ≤ X → X/q.totient ≤ ε*Real.log X := by
  filter_upwards [totient_saving hd he,eventually_gt_atTop (1:ℝ)]
    with X h hx q hq hl hu
  have hp := Real.log_pos hx
  calc
    _ ≤ q*(Real.log X)^(1-δ)/q.totient := by gcongr
    _ = ((q:ℝ) / q.totient) * (Real.log X)^(1-δ) := by ring
    _ ≤ ε * (Real.log X)^δ * (Real.log X)^(1-δ) :=
      mul_le_mul_of_nonneg_right (h hu) (by positivity)
    _ = _ := by
      rw [mul_assoc,← Real.rpow_add hp,show δ+(1-δ) = 1 by ring,Real.rpow_one]

/-- At the very top of the range the lower coefficient is one. This statement
allows q as small as X/(log X)^(1-δ). The bound for counts is divided by log² X. -/
theorem upper_end (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      X/(Real.log X)^(1-δ) ≤ (q:ℝ) → (q:ℝ) ≤ X →
      (1-ε)*X*Real.log X ≤ V q X ∧
      (1-ε)*X*Real.log X ≤ variance q (primes X) logWeight ∧
      (1-ε)*X/Real.log X ≤ countVariance q X := by
  let c := (ε/2)/(1+ε/2)^2
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [common_diagonal (half_pos he),centre_saving hd hc,
    eventually_gt_atTop (1:ℝ)] with X h hs hx q hq hl hu
  have hp := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have hz := hs ((div_le_iff₀ (by positivity)).mp hl) hu
  have hb : ((1+ε/2)*X)^2 / q.totient ≤ ε/2*X*Real.log X := by
    calc
      _ = (1+ε/2)^2*X*(X/q.totient) := by ring
      _ ≤ (1+ε/2)^2*X*(c*Real.log X) := by gcongr
      _ = _ := by unfold c; field_simp
  have hm := down (h hu) (U := (1-ε)*X*Real.log X) (by linarith)
  refine ⟨hm.1,hm.2.1,?_⟩
  rw [div_le_iff₀ hL]
  apply le_of_mul_le_mul_right _ hL
  simpa only [sq,← mul_assoc] using hm.2.2

end
end PrimeVariance.Pairs
