module

public import ProofNotes.PairWeights
public import ProofNotes.PairEndpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A common asymptotic near the upper end of the range -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Pairs
@[expose] public section

open Unweighted

variable {s : Finset ℕ} {d h n q : ℕ} {δ ε C T X Y : ℝ} {w : ℕ → ℝ}

theorem all_allowed (hx : 1 < X) : allowed X (initial X) vonMangoldt := by
  refine ⟨Subset.rfl,fun n hn => ⟨vonMangoldt_nonneg,?_,fun _ => le_rfl⟩⟩
  have ha := (in_initial (zero_le_one.trans hx.le) n).mp hn
  exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast ha.1) ha.2)

theorem log_allowed (hx : 1 < X) : allowed X (primes X) logWeight := by
  refine ⟨filter_subset _ _,fun n hn => ?_⟩
  obtain ⟨hi,hp⟩ := mem_filter.mp hn
  have hl : (1:ℝ) ≤ n := by exact_mod_cast hp.one_le
  have hu := ((in_initial (zero_le_one.trans hx.le) n).mp hi).2
  exact ⟨Real.log_nonneg hl,Real.log_le_log (zero_lt_one.trans_le hl) hu,
    fun h => False.elim (h hp)⟩

theorem count_allowed (hx : 1 < X) : allowed X (primes X) (fun _ => Real.log X) :=
  ⟨filter_subset _ _,fun _ hn => ⟨(Real.log_pos hx).le,le_rfl,
    fun h => False.elim (h (mem_filter.mp hn).2)⟩⟩

theorem diagonal_cost (hw : allowed X s w) (q : ℕ) :
    unitMass q s (fun n => w n ^ 2) ≤ unitMass q s w * Real.log X := by
  simp only [unitMass,← sum_filter,sum_mul]
  refine sum_le_sum fun n hn => ?_
  have h := hw.2 n (mem_filter.mp hn).1
  rw [sq]
  exact mul_le_mul_of_nonneg_left h.2.1 h.1

theorem variance_scaled (q : ℕ) [NeZero q] (X : ℝ) :
    variance q (primes X) (fun _ => Real.log X) = countVariance q X * Real.log X ^ 2 := by
  have ha (a : (ZMod q)ˣ) : classMass q (primes X) (fun _ => Real.log X) a =
      (count q X a:ℝ) * Real.log X := by
    simp only [classMass,count,← sum_filter,sum_const,nsmul_eq_mul]
  have hb : unitMass q (primes X) (fun _ => Real.log X) / q.totient =
      centre q X * Real.log X := by
    simp only [unitMass,centre,← sum_filter,sum_const,nsmul_eq_mul]
    ring
  simp only [variance,varianceAt,ha,hb,← sub_mul,mul_pow,← sum_mul,countVariance]

theorem total_scaled (q : ℕ) (X : ℝ) :
    unitMass q (primes X) (fun _ => Real.log X) = scaled q X := by
  simp only [scaled,reduced,unitMass,← sum_filter,sum_const,nsmul_eq_mul]

theorem total_log (q : ℕ) (X : ℝ) :
    unitMass q (primes X) logWeight = weighted q X := by
  simp only [weighted,reduced,unitMass,logWeight,← sum_filter]

def above (q : ℕ) [NeZero q] (X T : ℝ) :=
  V q X ≤ T ∧ variance q (primes X) logWeight ≤ T ∧
  countVariance q X * Real.log X ^ 2 ≤ T

theorem all_upper (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X →
      above q X ((1+ε)*X*Real.log X + 262148 * series * X^2 / q.totient) := by
  filter_upwards [uniform_second,uniform_main he,scaled_main he,eventually_gt_atTop (1:ℝ)]
    with X hs hm hc hx q hq hu
  have hL := (Real.log_pos hx).le
  have hb {t : Finset ℕ} {v : ℕ → ℝ} (ha : allowed X t v)
      (hm : unitMass q t v ≤ (1+ε)*X) :
      variance q t v ≤ (1+ε)*X*Real.log X + 262148 * series * X^2 / q.totient := by
    rw [variance_eq]
    refine le_trans (sub_le_self _ (by positivity)) ((hs ha q).trans ?_)
    exact add_le_add ((diagonal_cost ha q).trans (mul_le_mul_of_nonneg_right hm hL)) le_rfl
  have ht := (hm hu).2.1
  refine ⟨hb (all_allowed hx) ht,hb (log_allowed hx) ?_,?_⟩
  · rw [total_log]
    exact (mass_sandwich q X).1.trans ht
  · rw [← variance_scaled]
    exact hb (count_allowed hx) ((total_scaled q X).le.trans (hc q))

/-- All three values are within D of X log X. In the last expression every
prime carries weight log X, so the scale is identical. -/
def withinError (q : ℕ) [NeZero q] (X D : ℝ) :=
  |V q X - X*Real.log X| ≤ D ∧
  |variance q (primes X) logWeight - X*Real.log X| ≤ D ∧
  |countVariance q X * Real.log X ^ 2 - X*Real.log X| ≤ D

theorem error_mono [NeZero q] {D E : ℝ} (hd : withinError q X D) (he : D ≤ E) :
    withinError q X E :=
  ⟨hd.1.trans he,hd.2.1.trans he,hd.2.2.trans he⟩

/-- Uniform in every integer q from 1 through X. The coefficient C of the
class-size term is absolute. It is fixed before the diagonal error. -/
theorem whole_range :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X →
      withinError q X (ε*X*Real.log X + C*X^2/q.totient) := by
  let C := 4 + 262148 * series
  have hh : 0 ≤ 262148*series := mul_nonneg (by norm_num) series_nonneg
  have hc : 4 ≤ C := le_add_of_nonneg_right hh
  refine ⟨C,by linarith,?_⟩
  intro ε he
  let η := min ε 1
  have ha : 0 < η := by unfold η; positivity
  have ha' : η ≤ 1 := min_le_right _ _
  filter_upwards [common_diagonal ha,all_upper he,eventually_ge_atTop (1:ℝ)]
    with X hl hu hx q hq hX
  have hv : η*X*Real.log X ≤ ε*X*Real.log X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (zero_le_one.trans hx)) (Real.log_nonneg hx)
  have he₁ : ((1+η)*X)^2 / q.totient ≤ C*X^2 / q.totient := by
    rw [mul_pow]
    have hi : (1+η)^2 ≤ C := by nlinarith
    gcongr
  have he₂ : 262148 * series * X^2 / q.totient ≤ C*X^2 / q.totient := by
    have hi : 262148*series ≤ C := le_add_of_nonneg_left (by norm_num)
    gcongr
  have hboth {v : ℝ}
      (hl : (1-η)*X*Real.log X - ((1+η)*X)^2 / q.totient ≤ v)
      (hu : v ≤ (1+ε)*X*Real.log X + 262148 * series * X^2 / q.totient) :
      |v - X*Real.log X| ≤ ε*X*Real.log X + C*X^2/q.totient :=
    abs_le.mpr ⟨by linarith only [hv,he₁,hl],by linarith only [he₂,hu]⟩
  have ht := hl hX
  have hs := hu hX
  exact ⟨hboth ht.1 hs.1,hboth ht.2.1 hs.2.1,hboth ht.2.2 hs.2.2⟩

/-- A sufficient criterion in terms of the number of reduced classes alone.
It recovers the asymptotic when X/φ(q) = o(log X). -/
theorem small_classes (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X →
      X/q.totient ≤ η*Real.log X → withinError q X (ε*X*Real.log X) := by
  obtain ⟨C,hC,h⟩ := whole_range
  refine ⟨ε/2/C,by positivity,?_⟩
  filter_upwards [h (ε/2) (half_pos he),eventually_ge_atTop (0:ℝ)] with X hv hx q hq hu hl
  refine error_mono (hv hu) ?_
  have hb : C*X^2 / q.totient ≤ ε/2*X*Real.log X := by
    calc
      _ = C*X*(X/q.totient) := by ring
      _ ≤ C*X*(ε/2/C*Real.log X) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by field_simp
  linarith

/-- All three variances are asymptotic to their respective diagonal scales
throughout X/(log X)^(1-δ) ≤ q ≤ X with δ fixed and positive. -/
theorem asymptotic (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      X/(Real.log X)^(1-δ) ≤ (q:ℝ) → (q:ℝ) ≤ X →
      |V q X - X*Real.log X| ≤ ε*X*Real.log X ∧
      |variance q (primes X) logWeight - X*Real.log X| ≤ ε*X*Real.log X ∧
      |countVariance q X - X/Real.log X| ≤ ε*X/Real.log X := by
  obtain ⟨η,hη,h⟩ := small_classes he
  filter_upwards [h,centre_saving hd hη,eventually_gt_atTop (1:ℝ)]
    with X hs hh hx q hq hl hu
  have hp := Real.log_pos hx
  have hw := hs hu (hh ((div_le_iff₀ (by positivity)).mp hl) hu)
  refine ⟨hw.1,hw.2.1,?_⟩
  have he : countVariance q X * Real.log X ^ 2 - X*Real.log X =
      (countVariance q X - X/Real.log X) * Real.log X ^ 2 := by field_simp
  have hc := hw.2.2
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg (Real.log X)),sq,← mul_assoc] at hc
  rw [le_div_iff₀ hp]
  exact le_of_mul_le_mul_right hc hp

end
end PrimeVariance.Pairs
