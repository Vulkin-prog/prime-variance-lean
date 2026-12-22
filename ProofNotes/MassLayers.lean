module

public import ProofNotes.LateZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averaging all cutoffs in the totient bound -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

/-- Count integer thresholds above log d. The remaining indices are
strictly below the integer part of log d. -/
theorem threshold_count (hd : 0 < d) (n : ℕ) :
    (n:ℝ) ≤ Real.log d + ∑ j ∈ range n, if (d:ℝ) ≤ Real.exp (j+1) then 1 else 0 := by
  let f (j : ℕ) := (d:ℝ) ≤ Real.exp (j+1)
  have h₀ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp := zero_lt_one.trans_le h₀
  have hu : (range n).filter (fun j => ¬f j) ⊆ range ⌊Real.log d⌋₊ := by
    intro j hj
    have hh := (Real.lt_log_iff_exp_lt hp).mpr (lt_of_not_ge (mem_filter.mp hj).2)
    rw [mem_range]
    exact Nat.le_floor (by simpa using hh.le : ((j+1:ℕ):ℝ) ≤ Real.log d)
  have hk := card_le_card hu
  rw [card_range] at hk
  have hj := (Nat.cast_le.mpr hk).trans (Nat.floor_le (Real.log_nonneg h₀))
  have hi := card_filter_add_card_filter_not (s := range n) f
  rw [card_range] at hi
  rw [sum_boole]
  have hw := congrArg (Nat.cast : ℕ → ℝ) hi
  rw [Nat.cast_add] at hw
  change (n:ℝ) ≤ _ + (((range n).filter f).card:ℝ)
  linarith

theorem layer_sum (n : ℕ) (C : ℝ) :
    ∑ j ∈ range n, ((j:ℝ)+1+C) = (n:ℝ)*(C+(n+1)/2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem volume_layers (q : ℕ) [NeZero q] (n : ℕ) :
    (n:ℝ)*total q ≤ volume q (fun a => Real.log a) +
      ∑ j ∈ range n, bandMass (band 1 (Real.exp (j+1))) := by
  let f := fun j : ℕ => fun a : ℕ => if (a:ℝ) ≤ Real.exp (j+1) then (1:ℝ) else 0
  have hh (j : ℕ) : volume q (f j) ≤ bandMass (band 1 (Real.exp (j+1))) := by
    simp only [volume,f,mul_ite,mul_one,mul_zero,← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => wt_nonneg a)
    intro a ha
    obtain ⟨hl,hu⟩ := mem_filter.mp ha
    exact (mem_band (by positivity) a).mpr ⟨⟨by exact_mod_cast pos hl,hu⟩,
      (mem_locals.mp hl).2.2⟩
  have he : volume q (fun a => ∑ j ∈ range n, f j a) =
      ∑ j ∈ range n, volume q (f j) := by
    simp only [volume,mul_sum]
    rw [sum_comm]
  rw [mul_comm (n:ℝ),← volume_const]
  apply le_trans _ (add_le_add le_rfl (sum_le_sum (fun j _ => hh j)))
  rw [← he,← volume_add]
  exact volume_mono (fun _ ha => threshold_count (pos ha) n)

theorem twice_mean [NeZero q] (hC : ∀ {Y : ℝ}, 1 ≤ Y →
    bandMass (band 1 Y) ≤ Real.log Y + C)
    (hH : 0 < H) (h : BandOverlap.dens q * volume q (fun a => Real.log a) ≤ H) :
    total q ≤ 2*H + 2*C+2 := by
  let k := ⌈2*H⌉₊
  have hk : 2*H ≤ k := Nat.le_ceil _
  have hp : (0:ℝ) < k := by linarith
  have hu : (k:ℝ) < 2*H+1 := Nat.ceil_lt_add_one (by positivity)
  have ht : 0 ≤ total q := by unfold total; positivity
  have hv := mul_le_mul_of_nonneg_right h ht
  rw [mul_right_comm,cancel,one_mul] at hv
  have he : ∑ j ∈ range k, bandMass (band 1 (Real.exp (j+1))) ≤
      (k:ℝ)*(C+(k+1)/2) := by
    rw [← layer_sum]
    refine sum_le_sum fun j _ => ?_
    have hi := hC (Real.one_le_exp (by positivity : 0 ≤ (j:ℝ)+1))
    rwa [Real.log_exp] at hi
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_right hk ht,volume_layers q k,hv,he,
    mul_lt_mul_of_pos_left hu hp]

theorem totient_twice :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ Real.log X →
      ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X → total q ≤ C + 2*Real.log (Real.log X) := by
  obtain ⟨C,hC,h⟩ := band_asymptotic
  refine ⟨2*C+6,by linarith,?_⟩
  intro X hx q _ hq
  have hh {Y : ℝ} (hy : 1 ≤ Y) : bandMass (band 1 Y) ≤ Real.log Y + C := by
    have hu := (abs_le.mp (h le_rfl hy)).2
    rw [div_one] at hu
    linarith
  exact (twice_mean hh (by linarith [Real.log_nonneg hx]) (average_log_le hq hx)).trans_eq
    (by ring)

end
end PrimeVariance.ConductorSieve
