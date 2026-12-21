module

public import PrimeVariance.Imprimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite transfer from large primitive conductors to the full empirical variance -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open DirichletCharacter

variable {q d : ℕ} {K X M E T : ℝ} {a : ℕ → ℂ} {N : Finset ℕ}

theorem perturb (hK : 0 < K) {x y : ℂ} (h : ‖x-y‖ ≤ 2*K^2) :
    (K-1)*‖y‖^2 ≤ K*(‖x‖^2 + 4*K^5) := by
  have hh : ‖y‖ ≤ ‖x‖ + 2*K^2 := by
    have hu := norm_le_norm_add_norm_sub' y x
    rw [norm_sub_rev] at hu
    exact hu.trans (add_le_add_right h _)
  have he : ‖y‖^2 - 4*‖y‖*K^2 ≤ ‖x‖^2 := by
    nlinarith only [sq_nonneg (‖x‖-‖y‖),mul_le_mul_of_nonneg_left hh (norm_nonneg y)]
  nlinarith only [sq_nonneg (‖y‖ - 2*K^3), mul_le_mul_of_nonneg_left he hK.le]

def raw (N : Finset ℕ) (a : ℕ → ℂ) {q : ℕ} (χ : DC q) :=
  ∑ n ∈ N, mangoldtWeight a n * χ n

theorem piece_large [NeZero q] (h : Bounds X K) (hq : (q : ℝ) ≤ X) (hN : Within N X)
    (ha : ∀ n ∈ N, ‖a n‖ ≤ K) (hd : d ∣ q) (hd' : 1 < d)
    (hM : M ≤ E*K) (hm : d%4 ≠ 2 → ∀ σ, M ≤ mean d σ (fun χ => ‖raw N a χ‖^2)) :
    (primitive d).card * (M - E - 4*K^5) ≤ piece q d (raw N a) := by
  have hK := h.pos
  have : NeZero d := ⟨(zero_lt_one.trans hd').ne'⟩
  have he := primitive_average hm
  let c : ℝ := (primitive d).card
  have hc : 0 ≤ c := by unfold c; positivity
  apply le_of_mul_le_mul_left _ hK
  calc
    _ ≤ (K-1)*((primitive d).card * M) - K*(c*(4*K^5)) := by
      change K*(c*_) ≤ (K-1)*(c*M) - _
      linarith only [mul_le_mul_of_nonneg_left hM hc]
    _ ≤ (K-1)*(∑ χ ∈ primitive d, ‖raw N a χ‖^2) - K*(c*(4*K^5)) :=
      sub_le_sub (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h.one)) le_rfl
    _ ≤ _ := by
      rw [sub_le_iff_le_add, ← mul_add, piece_primitive _ hd hd']
      have hh : c*(4*K^5) = ∑ _χ ∈ primitive d, 4*K^5 := by rw [sum_const,nsmul_eq_mul]
      rw [hh,← sum_add_distrib,mul_sum, mul_sum]
      exact sum_le_sum fun χ _ => perturb hK (lift_error h hq hN ha hd χ)

theorem piece_uniform [NeZero q] (h : Bounds X K) (hq : (q : ℝ) ≤ X) (hN : Within N X)
    (ha : ∀ n ∈ N, ‖a n‖ ≤ K) (hd : d ∣ q) (hT : 1 < q/T) (hE : 0 ≤ E)
    (hM : M ≤ E*K) (hm : q/T ≤ d → d%4 ≠ 2 →
      ∀ σ, M ≤ mean d σ (fun χ => ‖raw N a χ‖^2)) :
    (primitive d).card * (M - E - 4*K^5) ≤ piece q d (raw N a) + q/T*(E*K) := by
  have hK := h.pos
  have hd' := Nat.pos_of_dvd_of_pos hd (NeZero.pos q)
  have : NeZero d := ⟨hd'.ne'⟩
  rcases le_total ((q:ℝ)/T) d with hh|hh
  · have hh' : 1 < d := by exact_mod_cast hT.trans_le hh
    exact (piece_large h hq hN ha hd hh' hM (hm hh)).trans
      (le_add_of_nonneg_right (mul_nonneg (zero_lt_one.trans hT).le (by positivity)))
  · apply le_trans _ (le_add_of_nonneg_left (piece_nonneg _ _ _))
    have hc : ((primitive d).card : ℝ) ≤ q/T :=
      (Nat.cast_le.mpr ((card_le_totient _).trans (Nat.totient_le _))).trans hh
    exact (mul_le_mul_of_nonneg_left (show M-E-4*K^5 ≤ E*K by
      linarith [show 0 ≤ K^5 by positivity]) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))


theorem discard_cost [NeZero q] (h : Bounds X K) (hq : (q:ℝ) ≤ X)
    (hT : K^3 ≤ T) (hE : 0 ≤ E) :
    (q.divisors.card : ℝ) * (q/T * (E*K)) ≤ q.totient * E := by
  have ht := Nat.totient_pos.mpr (NeZero.pos q)
  have hc := h.small (NeZero.pos q) hq
  have hK := h.pos
  have ht' := (by positivity : 0 < K^3).trans_le hT
  have hr := (div_le_iff₀ (by positivity)).mp (h.ratio (NeZero.pos q) hq)
  calc
    _ ≤ K * ((K*q.totient)/T * (E*K)) := by gcongr
    _ = q.totient * E * (K^3/T) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one ht').mpr hT)

/-- A finite form of the passage to induced characters in §7.
The two losses E are for small conductors and the change of prime sums. -/
theorem transfer [NeZero q] (h : Bounds X K) (hq : (q : ℝ) ≤ X) (hN : Within N X)
    (ha : ∀ n ∈ N, ‖a n‖ ≤ K) (hT : 1 < q/T) (hT' : K^3 ≤ T) (hE : 0 ≤ E)
    (hM : M ≤ E*K) (hm : ∀ d ∈ q.divisors, q/T ≤ d → d%4 ≠ 2 →
      ∀ σ, M ≤ mean d σ (fun χ => ‖raw N a χ‖^2)) :
    M - 2*E - 4*K^5 ≤ liftedMass q (raw N a) := by
  have hs := sum_le_sum (fun d hd => piece_uniform h hq hN ha (Nat.dvd_of_mem_divisors hd)
    hT hE hM (hm d hd))
  rw [← sum_mul,conductor_mass,sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  rw [lifted_eq,le_div_iff₀ (totient_pos _)]
  linarith only [hs,discard_cost h hq hT' hE]
end Mixed

end
end PrimeVariance
