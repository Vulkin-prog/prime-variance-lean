module

public import ProofNotes.PairSize
public import ProofNotes.PairShifts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From genuine prime pairs to Mangoldt pairs -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Pairs
@[expose] public section

open BandOverlap Unweighted

variable {s : Finset ℕ} {d h n q : ℕ} {C X Y : ℝ} {w : ℕ → ℝ}

/-- Allow either ordinary primes with weight at most log X or a smaller
weight at every prime power. Only indices in s are tested. -/
def allowed (X : ℝ) (s : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  s ⊆ initial X ∧ ∀ n ∈ s, 0 ≤ w n ∧ w n ≤ Real.log X ∧ (¬n.Prime → w n ≤ Λ n)

def losses (X : ℝ) (n : ℕ) : ℝ :=
  excess n + if n ∈ initial (X^(1/4:ℝ)) then Real.log X else 0

theorem losses_nonneg (hx : 1 < X) (n : ℕ) : 0 ≤ losses X n := by
  refine add_nonneg (excess_nonneg n) ?_
  split_ifs
  · exact (Real.log_pos hx).le
  · exact le_rfl

theorem losses_upper :
    ∀ᶠ X : ℝ in atTop, (∑ n ∈ initial X, losses X n) * Real.log X ≤ X := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let c := |C|+4
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).def (inv_pos.mpr hc)]
    with X hx hl
  have hp := zero_lt_one.trans hx
  have hL := (Real.log_pos hx).le
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg hL,← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg X)] at hl
  have hh : (∑ n ∈ initial X, losses X n) ≤ c*√X := by
    unfold c losses
    rw [sum_add_distrib,excess_total]
    linarith [tiny_primes hx,(hC X).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg X))]
  exact (mul_le_mul hh hl hL (by positivity)).trans_eq (by
    rw [mul_mul_mul_comm,mul_inv_cancel₀ hc.ne',one_mul,Real.mul_self_sqrt hp.le])

theorem loss_covers (hx : 1 < X) (hw : allowed X s w) (hn : n ∈ s)
    (hbad : ¬(X^(1/64:ℝ) < (n:ℝ) ∧ n.Prime)) : w n ≤ losses X n := by
  by_cases hp : n.Prime
  · have hl : (n:ℝ) ≤ X^(1/64:ℝ) := le_of_not_gt (fun h => hbad ⟨h,hp⟩)
    have hm : n ∈ initial (X^(1/4:ℝ)) := (in_initial
      (Real.rpow_nonneg (zero_le_one.trans hx.le) _) _).mpr
        ⟨hp.pos,hl.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num))⟩
    rw [losses,ite_eq_left hm,excess_zero hp,zero_add]
    exact (hw.2 n hn).2.1
  · refine (hw.2 n hn).2.2 hp |>.trans ?_
    rw [losses,excess,ite_eq_right hp,sub_zero]
    refine le_add_of_nonneg_right ?_
    split_ifs
    · exact (Real.log_pos hx).le
    · exact le_rfl

theorem weigh_pair (hx : 1 < X) (hw : allowed X s w) (hn : n ∈ s) (hm : n+h ∈ s) :
    w n * w (n+h) ≤
      (if n ∈ twins h X (X^(1/64:ℝ)) then Real.log X^2 else 0) +
      (losses X n + losses X (n+h)) * Real.log X := by
  obtain ⟨hn₀,hn₁,_⟩ := hw.2 _ hn
  obtain ⟨hm₀,hm₁,_⟩ := hw.2 _ hm
  have hL := (Real.log_pos hx).le
  have h₀ := losses_nonneg hx n
  have h₁ := losses_nonneg hx (n+h)
  split_ifs with ht
  · rw [sq]
    exact (mul_le_mul hn₁ hm₁ hm₀ hL).trans (le_add_of_nonneg_right (by positivity))
  · rw [zero_add]
    by_cases hr : X^(1/64:ℝ) < (n:ℝ) ∧ n.Prime
    · have hp : ¬(n+h).Prime := fun he => ht (mem_filter.mpr ⟨hw.1 hn,hr.1,hr.2,he⟩)
      rw [mul_comm (w n)]
      exact mul_le_mul ((loss_covers hx hw hm (fun h => hp h.2)).trans
        (le_add_of_nonneg_left h₀)) hn₁ hn₀ (by positivity)
    · exact mul_le_mul ((loss_covers hx hw hn hr).trans
        (le_add_of_nonneg_right h₁)) hm₁ hm₀ (by positivity)

/-- Any subcollection of pairs is allowed, including coprimality restrictions. -/
theorem weighted_pairs :
    ∀ᶠ X : ℝ in atTop, ∀ {s w}, allowed X s w → ∀ {h : ℕ}, 0 < h →
    ∀ {t : Finset ℕ}, t ⊆ s → (∀ n ∈ t, n+h ∈ s) →
      (∑ n ∈ t, w n * w (n+h)) ≤ 131074 * X * total h := by
  filter_upwards [eventually_gt_atTop (1:ℝ),losses_upper,prime_pairs]
    with X hx hl hc s w hw h hh t ht ht'
  have hp := zero_lt_one.trans hx
  have hL := (Real.log_pos hx).le
  have h₀ : (∑ n ∈ t, losses X n) ≤ ∑ n ∈ initial X, losses X n :=
    sum_le_sum_of_subset_of_nonneg (ht.trans hw.1) (fun _ _ _ => losses_nonneg hx _)
  have h₁ : (∑ n ∈ t, losses X (n+h)) ≤ ∑ n ∈ initial X, losses X n := by
    have hi : Set.InjOn (· + h) (↑t : Set ℕ) := fun _ _ _ _ he => Nat.add_right_cancel he
    rw [← sum_image hi]
    exact sum_le_sum_of_subset_of_nonneg
      (image_subset_iff.mpr fun n hn => hw.1 (ht' n hn)) (fun _ _ _ => losses_nonneg hx _)
  have h₂ : (∑ n ∈ t with n ∈ twins h X (X^(1/64:ℝ)), Real.log X ^ 2) ≤
      131072 * X * total h := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (show {n ∈ t | n ∈ twins h X (X^(1/64:ℝ))} ⊆ twins h X (X^(1/64:ℝ))
        from fun _ hn => (mem_filter.mp hn).2) (fun _ _ _ => sq_nonneg _)) ?_
    rw [sum_const,nsmul_eq_mul]
    exact hc hh
  refine (sum_le_sum (s := t) fun n hn => weigh_pair hx hw (ht hn) (ht' n hn)).trans ?_
  rw [sum_add_distrib,← sum_filter,← sum_mul,sum_add_distrib]
  linarith only [h₂,mul_le_mul_of_nonneg_right h₀ hL,
    mul_le_mul_of_nonneg_right h₁ hL,hl,mul_le_mul_of_nonneg_left (total_one hh) hp.le]

theorem uniform_second :
    ∀ᶠ X : ℝ in atTop, ∀ {s w}, allowed X s w → ∀ (q : ℕ) [NeZero q],
      (∑ a, classMass q s w a ^ 2) ≤
        unitMass q s (fun n => w n ^ 2) + (262148 * series) * X^2 / q.totient := by
  filter_upwards [weighted_pairs,eventually_ge_atTop (0:ℝ)] with X h hx s w hw q hq
  have hs : ∀ i ∈ s, ∀ j ∈ s, (j:ℝ) < i + X := by
    intro i hi j hj
    have h₁ := ((in_initial hx i).mp (hw.1 hi)).1
    have h₂ := ((in_initial hx j).mp (hw.1 hj)).2
    exact h₂.trans_lt (lt_add_of_pos_left X (by positivity))
  have he : (∑ n ∈ s, ∑ m ∈ s with n < m, kernel q w n m) =
      ∑ k ∈ shifts q X, ∑ n ∈ s with n.Coprime q ∧ n+k*q ∈ s, w n * w (n+k*q) := by
    calc
      _ = ∑ n ∈ s, ∑ k ∈ shifts q X with n.Coprime q ∧ n+k*q ∈ s, w n * w (n+k*q) :=
        sum_congr rfl fun _ hn => one_row q w hs hn
      _ = _ := by simp only [sum_filter]; rw [sum_comm]
  rw [triangle,he]
  refine add_le_add le_rfl ?_
  have hb (k : ℕ) (hk : k ∈ shifts q X) :
      (∑ n ∈ s with n.Coprime q ∧ n+k*q ∈ s, w n * w (n+k*q)) ≤ 131074*X*total (k*q) :=
    h hw (Nat.mul_pos (mem_shifts.mp hk).1 (NeZero.pos q)) (filter_subset _ _)
      (fun _ hn => (mem_filter.mp hn).2.2)
  calc
    _ ≤ 2*(∑ k ∈ shifts q X, 131074*X*total (k*q)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hb) (by norm_num)
    _ = 2*(131074*X * ∑ k ∈ shifts q X, total (k*q)) := by rw [← mul_sum]
    _ ≤ 2*(131074*X * (X*series/q.totient)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (shift_average q hx) (by positivity)) (by norm_num)
    _ = _ := by ring

end
end PrimeVariance.Pairs
