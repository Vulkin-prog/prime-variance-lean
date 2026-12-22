module

public import ProofNotes.PairEuler
public import ProofNotes.PairFormula
public import PrimeVariance.WeightBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the factor from the primes that divide the difference -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Pairs
@[expose] public section

open BandOverlap Mixed

variable {s : Finset ℕ} {d h n q : ℕ} {X Y : ℝ}

/-- Reuse the same convergent majorant as for the mass of a band. -/
theorem inverse_bound (hd : 0 < d) :
    1 / ((d:ℝ)*d.totient) ≤ BandEstimate.error d := by
  have ht := Nat.totient_pos.mpr hd
  have he : (1:ℝ) ≤ d.divisors.card := by
    exact_mod_cast card_pos.mpr (show d.divisors.Nonempty from ⟨d,Nat.mem_divisors_self _ hd.ne'⟩)
  have hl := Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
  have hw : (d:ℝ)/d.totient ≤ (d.divisors.card:ℝ)^2 * (1+2*Real.log d) := by
    apply (totient_ratio hd).trans
    apply (show (d.divisors.card:ℝ) ≤ (d.divisors.card:ℝ)^2 by nlinarith).trans
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
  unfold BandEstimate.error
  rw [show 1/((d:ℝ)*d.totient) = ((d:ℝ)/d.totient)/d^2 by field_simp]
  exact div_le_div_of_nonneg_right hw (by positivity)

def series := ∑' d : ℕ, BandEstimate.error d

theorem series_nonneg : 0 ≤ series :=
  tsum_nonneg BandEstimate.error_nonneg

theorem total_average (hs : Within s X) (hx : 0 ≤ X) :
    (∑ h ∈ s, total h) ≤ X * series := by
  calc
    _ ≤ ∑ h ∈ s, ∑ d ∈ h.divisors, (1:ℝ)/d.totient := by
      refine sum_le_sum fun h hh => ?_
      let : NeZero h := ⟨(hs h hh).1.ne'⟩
      rw [BandOverlap.total,← local_mass]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ X * ∑ d ∈ initial X, BandEstimate.error d := by
      rw [sum_pairs hs (fun d _ => (1:ℝ)/d.totient),mul_sum]
      refine sum_le_sum fun d hd => ?_
      have hd' := (within_initial _ _ hd).1
      have hh : Within (partners s X d) (X/d) := by
        intro n hn
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
        refine ⟨(within_initial _ _ h₁).1,(le_div_iff₀ (by positivity)).mpr ?_⟩
        rw [mul_comm,← Nat.cast_mul]
        exact (hs _ h₂).2
      rw [sum_const,nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right (card_within hh (by positivity))
        (by positivity : 0 ≤ (1:ℝ)/d.totient)) ?_
      rw [show X/d * (1/(d.totient:ℝ)) = X*(1/((d:ℝ)*d.totient)) by ring]
      exact mul_le_mul_of_nonneg_left (inverse_bound hd') hx
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (BandEstimate.error_summable.sum_le_tsum _ (fun d _ => BandEstimate.error_nonneg d)) hx

theorem shift_average (q : ℕ) [NeZero q] (hx : 0 ≤ X) :
    (∑ h ∈ shifts q X, total (h*q)) ≤ X * series / q.totient := by
  have hq := NeZero.pos q
  have hw : Within (shifts q X) (X/q) := by
    intro h hh
    obtain ⟨hl,hu⟩ := mem_shifts.mp hh
    exact ⟨hl,(le_div_iff₀ (by positivity)).mpr hu.le⟩
  calc
    _ ≤ ∑ h ∈ shifts q X, total h * total q :=
      sum_le_sum fun h hh => total_product (hw h hh).1 hq
    _ ≤ X/q * series * total q := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (total_average hw (by positivity))
        (zero_le_one.trans (total_one hq))
    _ = _ := by
      have ht := totient_pos q
      unfold total
      field_simp

end
end PrimeVariance.Pairs
