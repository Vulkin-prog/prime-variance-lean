module

public import ProofNotes.WindowWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Differences of two entries on the same interval -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.Endpoints
@[expose] public section

open Pairs Unweighted Mixed BandOverlap

variable {x X Y Z C A D ε δ : ℝ} {S T : Finset ℕ} {d h n m p q : ℕ}
variable {g : ℕ → ℕ} {w : ℕ → ℝ} {c : ℕ → ℂ}

def forward (d : ℕ) (w : ℕ → ℝ) (n m : ℕ) :=
  if m < n ∧ (n:ZMod d) = m then w n*w m else 0

def same (d : ℕ) (w : ℕ → ℝ) (n m : ℕ) :=
  if (n:ZMod d) = m then w n*w m else 0

theorem Window.separate (t : Window x Z) (hs : S ⊆ interval x Z)
    (hn : n ∈ S) (hm : m ∈ S) : (n:ℝ) < m+Z := by
  have hn' := (Pairs.mem_interval t.start (zero_le_one.trans t.lt.le)).mp (hs hn)
  have hm' := (Pairs.mem_interval t.start (zero_le_one.trans t.lt.le)).mp (hs hm)
  linarith

theorem forward_sum [NeZero d] (t : Window x Z) (w : ℕ → ℝ)
    (hs : S ⊆ interval x Z) (hn : n ∈ S) :
    (∑ m ∈ S, forward d w n m) =
      ∑ k ∈ shifts d Z, if k*d ≤ n ∧ n-k*d ∈ S then w n*w (n-k*d) else 0 := by
  simp only [forward,← sum_filter]
  symm
  refine sum_bij (fun k _ => n-k*d) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hl,hu,hm⟩ := mem_filter.mp hk
    have hp := Nat.mul_pos (mem_shifts.mp hl).1 (NeZero.pos d)
    refine mem_filter.mpr ⟨hm,by omega,?_⟩
    rw [eq_comm,ZMod.natCast_eq_natCast_iff,Nat.modEq_iff_dvd' (Nat.sub_le _ _),
      Nat.sub_sub_self hu]
    exact dvd_mul_left _ _
  · intro a ha b hb he
    have h₁ := (mem_filter.mp ha).2.1
    have h₂ := (mem_filter.mp hb).2.1
    exact Nat.eq_of_mul_eq_mul_right (NeZero.pos d) (by omega)
  · intro m hm
    obtain ⟨hm,hl,he⟩ := mem_filter.mp hm
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hl.le).mp
      ((ZMod.natCast_eq_natCast_iff n m d).mp he).symm
    rw [mul_comm] at hk
    have heq : n-k*d = m := by omega
    have hp : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hk; omega
    have hr : (k:ℝ)*d < Z := by
      rw [← Nat.cast_mul,← hk,Nat.cast_sub hl.le]
      linarith [t.separate hs hn hm]
    exact ⟨k,mem_filter.mpr ⟨mem_shifts.mpr ⟨hp,hr⟩,by omega,by rwa [heq]⟩,heq⟩

theorem split_same (S : Finset ℕ) (d : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ S, ∑ m ∈ S.erase n, same d w n m) =
      2 * ∑ n ∈ S, ∑ m ∈ S, forward d w n m := by
  have he (n m : ℕ) (hm : m ≠ n) : same d w n m = forward d w n m + forward d w m n := by
    rcases lt_or_gt_of_ne hm with h | h
    · simp [forward,same,h,not_lt.mpr h.le]
    · simp only [forward,same,h,not_lt.mpr h.le,false_and,ite_false,true_and,zero_add]
      simp only [eq_comm (a := (n : ZMod d)) (b := (m : ZMod d)),mul_comm (w n) (w m)]
  have hk (n : ℕ) (hn : n ∈ S) :
      ∑ m ∈ S.erase n, same d w n m =
        ∑ m ∈ S, (forward d w n m + forward d w m n) := by
    rw [← sum_erase_add _ _ hn]
    simp only [show forward d w n n = 0 by simp [forward],add_zero]
    exact sum_congr rfl fun m hm => he _ _ (mem_erase.mp hm).1
  rw [sum_congr rfl hk]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun n m => forward d w m n),two_mul]

def Cdiff := 3600000 * series

theorem Cdiff_nonneg : 0 ≤ Cdiff := mul_nonneg (by norm_num) series_nonneg

theorem differences :
    ∀ᶠ Z : ℝ in atTop, ∀ {x : ℝ} {w : ℕ → ℝ}, Window x Z →
      allowed (x+Z) (interval x Z) w → ∀ {S : Finset ℕ}, S ⊆ interval x Z →
      ∀ d : ℕ, ∀ [NeZero d],
        ∑ n ∈ S, ∑ m ∈ S.erase n, same d w n m ≤ Cdiff * Z^2/d.totient := by
  filter_upwards [weighted_relations] with Z hp x w t hw S hs d hd
  have hz := zero_lt_one.trans t.lt
  rw [split_same,sum_congr rfl (fun n hn => forward_sum (d := d) t w hs hn),sum_comm]
  calc
    _ ≤ 2 * ∑ k ∈ shifts d Z, 1800000 * Z * total (k*d) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun k hk => ?_
      rw [← sum_filter]
      refine hp t hw (g := fun n => n-k*d) (Nat.mul_pos (mem_shifts.mp hk).1 (NeZero.pos d))
        ((filter_subset _ _).trans hs) ?_ ?_
      · intro n hn m hm he
        have h₁ := (mem_filter.mp hn).2.1
        have h₂ := (mem_filter.mp hm).2.1
        simp only at he
        omega
      · intro n hn
        obtain ⟨hl,hm⟩ := (mem_filter.mp hn).2
        exact ⟨hs hm,Or.inl (Nat.add_sub_of_le hl).symm⟩
    _ ≤ 2*(1800000 * Z * (Z * series/d.totient)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (shift_average d hz.le)
        (by positivity)) (by norm_num)
    _ = _ := by unfold Cdiff; ring

/-- The diagonal and the differences for d=1 suffice to control the
subtracted term in the variance, without an estimate for prime counts. -/
theorem square_weight :
    ∀ᶠ Z : ℝ in atTop, ∀ {x : ℝ} {w : ℕ → ℝ}, Window x Z →
      allowed (x+Z) (interval x Z) w → ∀ {S : Finset ℕ}, S ⊆ interval x Z →
      (∑ n ∈ S, w n)^2 ≤ (Cdiff+72)*Z^2 := by
  filter_upwards [differences] with Z hp x w t hw S hs
  have hz := zero_lt_one.trans t.lt
  have hl : Real.log (x+Z) ≤ 6*√Z := by
    have hu := Real.log_le_rpow_div hz.le (by norm_num : (0:ℝ) < 1/2)
    rw [← Real.sqrt_eq_rpow] at hu
    linarith [t.log_le]
  have hdiag : (∑ n ∈ S, w n^2) ≤ 72*Z^2 := by
    calc
      _ ≤ ∑ _n ∈ S, (6*√Z)^2 := sum_le_sum fun n hn =>
        pow_le_pow_left₀ (hw.2 n (hs hn)).1 ((hw.2 n (hs hn)).2.1.trans hl) 2
      _ ≤ (2*Z)*(6*√Z)^2 := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs)).trans
          (window_length t.start t.lt.le)) (sq_nonneg _)
      _ = _ := by rw [mul_pow,Real.sq_sqrt hz.le]; ring
  have hf := hp t hw hs 1
  simp only [same,Subsingleton.elim (α := ZMod 1) _ (0 : ZMod 1),ite_true,Nat.totient_one,
    Nat.cast_one,div_one] at hf
  have he (n) (hn : n ∈ S) : (∑ m ∈ S, w n*w m) =
      (∑ m ∈ S.erase n, w n*w m)+w n^2 := by rw [← sum_erase_add _ _ hn,pow_two]
  rw [sq,sum_mul]
  simp only [mul_sum]
  rw [sum_congr rfl he,sum_add_distrib,add_mul]
  exact add_le_add hf hdiag

end
end PrimeVariance.Endpoints
