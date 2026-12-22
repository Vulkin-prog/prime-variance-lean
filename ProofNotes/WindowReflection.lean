module

public import ProofNotes.WindowShifts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairs reflected across a multiple of the modulus -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.Endpoints
@[expose] public section

open Pairs Unweighted Mixed BandOverlap

variable {x X Y Z C A D ε δ : ℝ} {S T : Finset ℕ} {d h n m p q : ℕ}
variable {g : ℕ → ℕ} {w : ℕ → ℝ} {c : ℕ → ℂ}

def reflected (d : ℕ) (w : ℕ → ℝ) (n m : ℕ) :=
  if (n:ZMod d) = -(m:ZMod d) then w n*w m else 0

def centres (d : ℕ) (x Z : ℝ) := interval (2*x/d) (2*Z/d)

theorem centre_bounds [NeZero d] (t : Window x Z) :
    h ∈ centres d x Z ↔ 2*x < (h:ℝ)*d ∧ (h:ℝ)*d ≤ 2*(x+Z) := by
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hz := zero_lt_one.trans t.lt
  have hx := t.start
  rw [centres,Pairs.mem_interval (by positivity) (by positivity),← add_div,div_lt_iff₀ hd,le_div_iff₀ hd,mul_add]

theorem reflection_sum [NeZero d] (t : Window x Z) (w : ℕ → ℝ)
    (hs : S ⊆ interval x Z) (hn : n ∈ S) :
    (∑ m ∈ S, reflected d w n m) =
      ∑ k ∈ centres d x Z, if n ≤ k*d ∧ k*d-n ∈ S then w n*w (k*d-n) else 0 := by
  simp only [reflected,← sum_filter]
  symm
  refine sum_bij (fun k _ => k*d-n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hl,hu,hm⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hm,?_⟩
    rw [eq_neg_iff_add_eq_zero,← Nat.cast_add,Nat.add_sub_of_le hu,ZMod.natCast_eq_zero_iff]
    exact dvd_mul_left _ _
  · intro a ha b hb he
    have h₁ := (mem_filter.mp ha).2.1
    have h₂ := (mem_filter.mp hb).2.1
    exact Nat.eq_of_mul_eq_mul_right (NeZero.pos d) (by omega)
  · intro m hm
    obtain ⟨hm,he⟩ := mem_filter.mp hm
    rw [eq_neg_iff_add_eq_zero,← Nat.cast_add,ZMod.natCast_eq_zero_iff] at he
    obtain ⟨k,hk⟩ := he
    rw [mul_comm] at hk
    have heq : k*d-n = m := by omega
    have hr : k ∈ centres d x Z := by
      obtain ⟨hl,hu⟩ := (Pairs.mem_interval t.start (zero_le_one.trans t.lt.le)).mp (hs hn)
      obtain ⟨hl',hu'⟩ := (Pairs.mem_interval t.start (zero_le_one.trans t.lt.le)).mp (hs hm)
      rw [centre_bounds t,← Nat.cast_mul,← hk,Nat.cast_add]
      constructor <;> linarith
    exact ⟨k,mem_filter.mpr ⟨hr,by omega,by rwa [heq]⟩,heq⟩

theorem reflection_average :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ {x : ℝ}, Window x Z →
      ∀ d : ℕ, ∀ [NeZero d], (d:ℝ) ≤ Z →
        ∑ k ∈ centres d x Z, total (k*d) ≤ 4*Z/d * (C + 4*Real.log (Real.log Z)) := by
  obtain ⟨C,hC,ht⟩ := totient_bound
  refine ⟨C+4*Real.log 4,by positivity,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with Z hl x t d hd hu
  have hp : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hz := zero_lt_one.trans t.lt
  have hL : 1 ≤ Real.log (Z^4) := by rw [Real.log_pow]; norm_num; linarith
  have hh : 4*Z^2 ≤ Z^4 := by
    have := t.length
    nlinarith [mul_le_mul_of_nonneg_right
      (show 4 ≤ Z^2 by nlinarith) (sq_nonneg Z)]
  have he (k : ℕ) (hk : k ∈ centres d x Z) :
      total (k*d) ≤ C+4*Real.log 4 + 4*Real.log (Real.log Z) := by
    obtain ⟨h₁,h₂⟩ := (centre_bounds t).mp hk
    have hk' : (0:ℝ) < (↑(k*d):ℝ) := by rw [Nat.cast_mul]; linarith [t.start]
    have : NeZero (k*d) := ⟨(Nat.cast_pos.mp hk').ne'⟩
    have hs : (↑(k*d):ℝ) ≤ Z^4 := by rw [Nat.cast_mul]; linarith [t.limit]
    apply (ht hL hs).trans
    rw [Real.log_pow,Real.log_mul (by norm_num) (Real.log_pos t.lt).ne']
    push_cast
    linarith
  have hn : ((centres d x Z).card:ℝ) ≤ 4*Z/d := by
    have hx := t.start
    apply (window_length (by positivity : 0 ≤ 2*x/d)
      (show 1 ≤ 2*Z/d from (one_le_div hp).mpr (by linarith))).trans_eq
    ring
  apply (sum_le_sum he).trans
  rw [sum_const,nsmul_eq_mul]
  have hl' := Real.log_nonneg hl
  exact mul_le_mul_of_nonneg_right hn (by positivity)

/-- The extra double logarithm allows the centre of reflection to lie in
a very short interval of multiples, far from zero. -/
theorem reflections :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ {x : ℝ} {w : ℕ → ℝ}, Window x Z →
      allowed (x+Z) (interval x Z) w → ∀ {S : Finset ℕ}, S ⊆ interval x Z →
      ∀ d : ℕ, ∀ [NeZero d], (d:ℝ) ≤ Z →
        ∑ n ∈ S, ∑ m ∈ S.erase n, reflected d w n m ≤
          7200000 * Z^2/d * (C + 4*Real.log (Real.log Z)) := by
  obtain ⟨C,hC,h⟩ := reflection_average
  refine ⟨C,hC,?_⟩
  filter_upwards [weighted_relations,h] with Z hp hb x w t hw S hs d hd hu
  have hz := zero_lt_one.trans t.lt
  apply le_trans (b := ∑ n ∈ S, ∑ m ∈ S, reflected d w n m)
  · refine sum_le_sum fun n hn => sum_le_sum_of_subset_of_nonneg (erase_subset n S)
      fun m hm _ => ?_
    unfold reflected
    split_ifs
    · exact mul_nonneg (hw.2 n (hs hn)).1 (hw.2 m (hs hm)).1
    · exact le_rfl
  rw [sum_congr rfl (fun n hn => reflection_sum (d := d) t w hs hn),sum_comm]
  calc
    _ ≤ ∑ k ∈ centres d x Z, 1800000 * Z * total (k*d) := by
      refine sum_le_sum fun k hk => ?_
      have hk' : (0:ℝ) < ↑(k*d) := by
        rw [Nat.cast_mul]
        linarith [((centre_bounds t).mp hk).1,t.start]
      rw [← sum_filter]
      refine hp t hw (g := fun n => k*d-n) (Nat.cast_pos.mp hk')
        ((filter_subset _ _).trans hs) ?_ ?_
      · intro n hn m hm he
        have h₁ := (mem_filter.mp hn).2.1
        have h₂ := (mem_filter.mp hm).2.1
        simp only at he
        omega
      · intro n hn
        obtain ⟨hl,hm⟩ := (mem_filter.mp hn).2
        exact ⟨hs hm,Or.inr (Nat.add_sub_of_le hl)⟩
    _ ≤ 1800000*Z * (4*Z/d * (C + 4*Real.log (Real.log Z))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hb t d hu) (by positivity)
    _ = _ := by ring

end
end PrimeVariance.Endpoints
