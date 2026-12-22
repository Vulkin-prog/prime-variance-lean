module

public import ProofNotes.JointTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Varying the width with the modulus -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Exceptions
@[expose] public section

open Mixed Vaughan Mixed.Exc Unweighted

variable {X Q P δ ε b ν u v r a B : ℝ} {q : ℕ} {f : ℝ → ℂ}

/-- The two linear expressions meet at q = X / B. -/
def profile (X B Q : ℝ) :=
  min (Real.log Q - Real.log X/2) ((3*Real.log Q + Real.log B)/2 - Real.log X)

theorem log_min_pos (hu : 0 < u) (hv : 0 < v) :
    Real.log (min u v) = min (Real.log u) (Real.log v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h,min_eq_left (Real.log_le_log hu h)]
  · rw [min_eq_right h,min_eq_right (Real.log_le_log hv h)]

theorem profile_eq (hx : 0 < X) (hq : 0 < Q) (hB : 0 < B) :
    profile X B Q = Real.log (√(min X (B*Q))*Q/X) := by
  rw [Real.log_div (by positivity) hx.ne',Real.log_mul (by positivity) hq.ne',
    Real.log_sqrt (by positivity),log_min_pos hx (by positivity),Real.log_mul hB.ne' hq.ne']
  unfold profile
  rcases le_total (Real.log X) (Real.log B+Real.log Q) with h | h
  · rw [min_eq_left h,min_eq_left (by linarith :
      Real.log Q-Real.log X/2 ≤ (3*Real.log Q+Real.log B)/2-Real.log X)]
    ring
  · rw [min_eq_right h,min_eq_right (by linarith :
      (3*Real.log Q+Real.log B)/2-Real.log X ≤ Real.log Q-Real.log X/2)]
    ring

theorem profile_move (B : ℝ) (ha : 0 < a) (hx : 1 ≤ X)
    (hu : Real.log u ≤ Real.log v + a*Real.log X) :
    profile X B u - ε*Real.log X ≤ profile X B v - (ε-2*a)*Real.log X := by
  have hn := mul_nonneg ha.le (Real.log_nonneg hx)
  unfold profile
  apply le_sub_iff_add_le.mpr
  apply le_min
  · linarith [min_le_left (Real.log u - Real.log X/2)
      ((3*Real.log u+Real.log B)/2-Real.log X)]
  · linarith [min_le_right (Real.log u - Real.log X/2)
      ((3*Real.log u+Real.log B)/2-Real.log X)]

theorem at_point (h : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hb : 0 < b) (he : b < 2*ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q B : ℝ}, 0 < Q → Q ≤ X → 0 < B →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ B/X^b ∧
        ∀ {q : ℕ} [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          joint f q X (profile X B Q-ε*Real.log X) 0 := by
  filter_upwards [power_saving h hf hb he] with X ht Q B hq hu hB
  have hx := hq.trans_le hu
  rw [profile_eq hx hq hB]
  obtain ⟨E,hE,hm⟩ := ht hq hu (by positivity : 0 < √(min X (B*Q)))
    (Real.sqrt_le_sqrt (min_le_left _ _))
  refine ⟨E,hE.trans ?_,hm⟩
  rw [Real.sq_sqrt (by positivity)]
  calc
    _ ≤ B*Q/(Q*X^b) := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = _ := by field_simp

def grid (a : ℝ) : Finset ℕ := range (⌊1/a⌋₊+1)

def point (X a : ℝ) (n : ℕ) := X^((n:ℝ)*a)

theorem point_bounds (hx : 1 < X) (ha : 0 < a) {n : ℕ} (hn : n ∈ grid a) :
    0 < point X a n ∧ point X a n ≤ X := by
  have hn' : (n:ℝ) ≤ 1/a :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hn))).trans (Nat.floor_le (by positivity))
  have hp := zero_lt_one.trans hx
  unfold point
  exact ⟨by positivity, (Real.rpow_le_rpow_of_exponent_le hx.le
    ((le_div_iff₀ ha).mp hn')).trans_eq (Real.rpow_one X)⟩

theorem locate (hx : 1 < X) (ha : 0 < a) (hu : 1 ≤ u) (hv : u ≤ X) :
    ∃ n ∈ grid a, point X a n ≤ u ∧ Real.log u ≤ Real.log (point X a n) + a*Real.log X := by
  have hp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  let t := Real.log u / (a * Real.log X)
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hu) (by positivity)
  have ht' : t ≤ 1/a := by
    have hh := Real.log_le_log (zero_lt_one.trans_le hu) hv
    unfold t
    field_simp
    exact hh
  have h₁ := (le_div_iff₀ (by positivity : 0 < a*Real.log X)).mp (Nat.floor_le ht)
  have h₂ := (div_lt_iff₀ (by positivity : 0 < a*Real.log X)).mp (Nat.lt_floor_add_one t)
  refine ⟨⌊t⌋₊,mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ht')),?_⟩
  unfold point
  rw [← Real.log_le_log_iff (by positivity) (zero_lt_one.trans_le hu),Real.log_rpow hp]
  constructor <;> linarith

/-- A bound along a finite grid suffices if the proposed width changes
by at most twice the change of log Q. -/
theorem use_grid {p : ℝ → ℝ → ℝ → ℝ} (hx : 1 < X) (ha : 0 < a) (hB : 0 < B)
    (hk : ((grid a).card:ℝ) ≤ X^a)
    (move : ∀ {u v : ℝ}, Real.log u ≤ Real.log v + a*Real.log X →
      p X B u - ε*Real.log X ≤ p X B v - (ε-2*a)*Real.log X)
    (ht : ∀ {Q : ℝ}, 0 < Q → Q ≤ X →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ B/X^(b+a) ∧
        ∀ {q : ℕ} [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          joint f q X (p X B Q-(ε-2*a)*Real.log X) 0) :
    ∃ E : Finset ℕ, (E.card:ℝ) ≤ B/X^b ∧
      ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X → q ∉ E →
        joint f q X (p X B q-ε*Real.log X) 0 := by
  have hp := zero_lt_one.trans hx
  have hs := fun n (hn : n ∈ grid a) =>
    ht (point_bounds hx ha hn).1 (point_bounds hx ha hn).2
  choose! F hc hm using hs
  refine ⟨(grid a).biUnion F,?_,?_⟩
  · calc
      _ ≤ ((∑ n ∈ grid a, (F n).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ = ∑ n ∈ grid a, ((F n).card:ℝ) := by simp
      _ ≤ ∑ _n ∈ grid a, B/X^(b+a) := sum_le_sum hc
      _ = (grid a).card * (B/X^(b+a)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ X^a * (B/X^(b+a)) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by rw [Real.rpow_add hp]; field_simp
  · intro q hq hu ho
    have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq.out
    obtain ⟨n,hn,hs',hl⟩ := locate hx ha hq' hu
    exact smaller_width hx.le (move hl)
      (hm n hn hs' hu fun h' => ho (mem_biUnion.mpr ⟨n,hn,h'⟩))

/-- The price of selecting one set for all moduli in [1,X] is absorbed
by an arbitrarily small reduction in the exponent. The threshold in X
is independent even of the positive real parameter B. -/
theorem uniform_profile (h : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hb : 0 < b) (he : b < 2*ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {B : ℝ}, 0 < B →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ B/X^b ∧
        ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X → q ∉ E →
          joint f q X (profile X B q-ε*Real.log X) 0 := by
  let a := (2*ε-b)/8
  have ha : 0 < a := by unfold a; linarith
  have hg : b+a < 2*(ε-2*a) := by unfold a; linarith
  filter_upwards [at_point h hf (add_pos hb ha) hg,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop ((grid a).card:ℝ))]
    with X ht hx hk B hB
  exact use_grid (p := profile) hx ha hB hk (fun h => profile_move B ha hx.le h)
    (fun hq hq' => ht hq hq' hB)

end
end PrimeVariance.Exceptions
