module

public import ProofNotes.WindowSieve
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed shifts with prime powers and the logarithm of the right endpoint -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.Endpoints
@[expose] public section

open Pairs Unweighted Mixed BandOverlap

variable {x X Y Z C A D ε δ : ℝ} {S T : Finset ℕ} {d h n m p q : ℕ}
variable {g : ℕ → ℕ} {w : ℕ → ℝ} {c : ℕ → ℂ}

/-- The ceiling on the endpoint will be automatic for intervals longer
than the square root of the ambient scale. -/
structure Window (x Z : ℝ) : Prop where
  start : 0 ≤ x
  length : 2 ≤ Z
  limit : x+Z ≤ 2*Z^2

theorem Window.lt (t : Window x Z) : 1 < Z := by linarith [t.length]

theorem Window.end_lt (t : Window x Z) : 1 < x+Z := by linarith [t.lt,t.start]

theorem Window.log_le (t : Window x Z) : Real.log (x+Z) ≤ 3*Real.log Z := by
  have hp := zero_lt_one.trans t.lt
  rw [show (3:ℝ) = (↑(3:ℕ) : ℝ) from by norm_num,← Real.log_pow]
  apply Real.log_le_log (zero_lt_one.trans t.end_lt)
  exact t.limit.trans (by rw [pow_succ Z 2,mul_comm (Z^2)]; exact mul_le_mul_of_nonneg_right t.length (sq_nonneg _))

theorem Window.subset (t : Window x Z) : interval x Z ⊆ initial (x+Z) :=
  interval_subset t.start (zero_le_one.trans t.lt.le)

theorem translated_losses :
    ∀ᶠ Z : ℝ in atTop, ∀ {x : ℝ}, Window x Z →
      (∑ n ∈ interval x Z, losses (x+Z) n) * Real.log (x+Z) ≤ Z := by
  obtain ⟨B,hB,hb⟩ := local_powers
  have hc : 0 < 3*(B+8) := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).def (inv_pos.mpr hc)]
    with Z hi x t
  have hz := zero_lt_one.trans t.lt
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg t.lt.le),
    abs_of_nonneg (Real.rpow_nonneg hz.le _),← Real.sqrt_eq_rpow] at hi
  have hl : (∑ n ∈ interval x Z, losses (x+Z) n) ≤ (B+8)*√Z := by
    unfold losses
    rw [sum_add_distrib,interval_excess x hz.le,add_mul]
    exact add_le_add (hb t.start t.lt.le t.limit) (small_end t.start t.lt)
  calc
    _ ≤ ((B+8)*√Z) * (3*((3*(B+8))⁻¹*√Z)) :=
      mul_le_mul hl (t.log_le.trans (by gcongr)) (Real.log_nonneg t.end_lt.le) (by positivity)
    _ = (√Z)^2 := by field_simp
    _ = _ := Real.sq_sqrt hz.le

def large_prime (Z : ℝ) (n : ℕ) := Z^(1/64:ℝ) < (n:ℝ) ∧ n.Prime

theorem Window.lost (t : Window x Z) (hw : allowed (x+Z) (interval x Z) w)
    (hn : n ∈ interval x Z) (hb : ¬large_prime Z n) : w n ≤ losses (x+Z) n :=
  loss_covers t.end_lt hw hn fun hh => hb
    ⟨(Real.rpow_le_rpow (zero_le_one.trans t.lt.le)
      (by linarith [t.start] : Z ≤ x+Z) (by norm_num : (0:ℝ) ≤ 1/64)).trans_lt hh.1,hh.2⟩

theorem Window.two_weights (t : Window x Z) (hw : allowed (x+Z) (interval x Z) w)
    (hn : n ∈ interval x Z) (hm : m ∈ interval x Z) :
    w n * w m ≤ (if large_prime Z n ∧ large_prime Z m then 9*Real.log Z^2 else 0) +
      (losses (x+Z) n + losses (x+Z) m)*Real.log (x+Z) := by
  obtain ⟨hn₀,hn₁,_⟩ := hw.2 _ hn
  obtain ⟨hm₀,hm₁,_⟩ := hw.2 _ hm
  have hl := Real.log_pos t.end_lt
  have h₀ := losses_nonneg t.end_lt n
  have h₁ := losses_nonneg t.end_lt m
  split_ifs with ht
  · have hb := mul_le_mul (hn₁.trans t.log_le) (hm₁.trans t.log_le) hm₀ (hl.le.trans t.log_le)
    exact (hb.trans_eq (by ring : 3*Real.log Z*(3*Real.log Z) = 9*Real.log Z^2)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [zero_add]
    by_cases h : large_prime Z n
    · rw [mul_comm (w n)]
      exact mul_le_mul ((t.lost hw hm (fun h' => ht ⟨h,h'⟩)).trans
        (le_add_of_nonneg_left h₀)) hn₁ hn₀ (by positivity)
    · exact mul_le_mul ((t.lost hw hn h).trans (le_add_of_nonneg_right h₁))
        hm₁ hm₀ (by positivity)

/-- Both common differences and fixed sums are covered. The bound is uniform
over all positive weighted subsets of the interval. -/
theorem weighted_relations :
    ∀ᶠ Z : ℝ in atTop, ∀ {x : ℝ} {w : ℕ → ℝ}, Window x Z →
      allowed (x+Z) (interval x Z) w →
      ∀ {h : ℕ} {S : Finset ℕ} {g : ℕ → ℕ}, 0 < h → S ⊆ interval x Z →
        Set.InjOn g S → (∀ n ∈ S, g n ∈ interval x Z ∧ relation h n (g n)) →
        ∑ n ∈ S, w n * w (g n) ≤ 1800000 * Z * total h := by
  filter_upwards [sifted_pairs,translated_losses] with Z hp hl x w t hw h S g hh hs hi hrel
  have hz := zero_lt_one.trans t.lt
  have he := Real.log_pos t.end_lt
  let T := {n ∈ S | large_prime Z n ∧ large_prime Z (g n)}
  have hT := hp hh t.start ((filter_subset _ _ : T ⊆ S).trans hs)
    (fun n hn => ⟨g n,(hrel n (mem_filter.mp hn).1).2,(mem_filter.mp hn).2⟩)
  have ht := hl t
  have h₁ := (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hs
    (fun n _ _ => losses_nonneg t.end_lt n)) he.le).trans ht
  have hg : S.image g ⊆ interval x Z := image_subset_iff.mpr (fun n hn => (hrel n hn).1)
  have h₂ := (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hg
    (fun n _ _ => losses_nonneg t.end_lt n)) he.le).trans ht
  rw [sum_image hi] at h₂
  apply (sum_le_sum (s := S) (fun n hn => t.two_weights hw (hs hn) (hrel n hn).1)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← sum_mul,sum_add_distrib,add_mul]
  have h₃ := mul_le_mul_of_nonneg_left (total_one hh) hz.le
  linarith

end
end PrimeVariance.Endpoints
