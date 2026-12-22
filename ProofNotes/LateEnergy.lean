module

public import ProofNotes.LateRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mean square stability of prime weights in either parity -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open Endpoints Mixed Unweighted
variable {x : ℝ} {a₁ a₂ z : ℕ → ℂ} {g h : ℕ → ℝ} {S : Finset ℕ}

theorem late_budget (hL : 1 ≤ L) (hz : 0 < Z)
    (hq : 0 < N) (hl : Z ≤ 2*N*L^(1-ρ)) :
    L^(ρ/3)*((B*L^(ρ/3)/L)^2*Cdiff*Z^2)/N ≤ (2*Cdiff)*B^2*(Z/L) := by
  have hp := zero_lt_one.trans_le hL
  have hh := Cdiff_nonneg
  have hi : L^(ρ/3)*((L^(ρ/3))^2)*Z ≤ 2*N*L := by
    apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ L^(ρ/3)*((L^(ρ/3))^2))).trans
    have hu : L^(ρ/3)*((L^(ρ/3))^2)*L^(1-ρ) = L := by
      rw [sq,← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp,
        show ρ/3+(ρ/3+ρ/3)+(1-ρ) = 1 by ring,Real.rpow_one]
    linarith only [congrArg (fun t => 2*N*t) hu]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ Cdiff*B^2)]

theorem late_mean (hr : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ {x B : ℝ} {g h : ℕ → ℝ} {z : ℕ → ℂ},
      Endpoints.Window x Z → PrimeWeights x Z g → PrimeWeights x Z h →
      (∀ n ∈ interval x Z, ‖z n‖ ≤ B) →
      ∀ {q : ℕ} [NeZero q], Z ≤ 2*q*(Real.log Z)^(1-ρ) → (q:ℝ) ≤ Z →
      ∀ σ, 0 < (family q σ).card →
        mean q σ (fun χ =>
          ‖evalSum (interval x Z) (bulk x Z (modulate (g-h) z)) χ‖^2) ≤
          C*B^2*(Z/Real.log Z) := by
  have hd : 0 < ρ/3 := by positivity
  obtain ⟨C,hC,h⟩ := energy_bound hd
  have hc := Cdiff_nonneg
  refine ⟨5*C*1376 + 5*C^2*(2*Cdiff),by positivity,?_⟩
  filter_upwards [h,late_major hd,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ))] with Z hh hp hL x B g k z t hw hv hz q hq hl hu σ hm
  have hi := hh t t.counts.bound (hp t hw hv hz) q hu σ hm
  apply hi.trans
  have hj := bulk_diagonal t hw hv hz q
  have hb := late_budget (B := B) hL (zero_lt_one.trans t.lt)
    (Nat.cast_pos.mpr (NeZero.pos q)) hl
  simp only [div_eq_mul_inv] at hj hb ⊢
  linarith only [mul_le_mul_of_nonneg_left hj hC.le,mul_le_mul_of_nonneg_left hb (sq_nonneg C)]

theorem combined_mean (x Z : ℝ) (z : ℕ → ℂ) (q : ℕ) (σ : Sign) :
    mean q σ (fun χ => ‖evalSum (interval x Z) z χ‖^2) ≤
      2 * mean q σ (fun χ => ‖evalSum (interval x Z) (bulk x Z z) χ‖^2) +
      2 * mean q σ (fun χ => ‖evalSum (interval x Z) (remainderTerm x Z z) χ‖^2) := by
  rw [← mean_mul,← mean_mul,← mean_add]
  refine mean_mono fun χ _ => ?_
  rw [restore]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
  linarith only [sq_nonneg (‖evalSum (interval x Z) (bulk x Z z) χ‖ -
    ‖evalSum (interval x Z) (remainderTerm x Z z) χ‖)]

/-- Each pair of prime weights costs O_ρ(B² Z/log Z) in mean square,
including for a moving interval and every nonempty primitive parity. -/
theorem square_saving (hr : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ {x B : ℝ} {g h : ℕ → ℝ} {z : ℕ → ℂ},
      Endpoints.Window x Z → PrimeWeights x Z g → PrimeWeights x Z h →
      (∀ n ∈ interval x Z, ‖z n‖ ≤ B) →
      ∀ {q : ℕ} [NeZero q], Z ≤ 2*q*(Real.log Z)^(1-ρ) → (q:ℝ) ≤ Z → q%4 ≠ 2 →
      ∀ σ, 0 < (family q σ).card →
        mean q σ (fun χ => ‖evalSum (interval x Z) (modulate g z) χ -
          evalSum (interval x Z) (modulate h z) χ‖^2) ≤ C*B^2*(Z/Real.log Z) := by
  obtain ⟨C,hC,h⟩ := late_mean hr
  refine ⟨2*C+2,by positivity,?_⟩
  filter_upwards [h,discard_mean,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with Z hb hd hL x B g k z t hw hv hz q hq hl hu h4 σ hm
  have hh : Z ≤ 2*q*Real.log Z :=
    hl.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hL
      (show 1-ρ ≤ 1 by linarith)).trans_eq (Real.rpow_one _)) (by positivity))
  simp only [← sub_eval]
  apply (combined_mean x Z _ q σ).trans
  linarith only [hb t hw hv hz hl hu σ hm,hd t hw hv hz hh hu h4 σ hm]

end
end PrimeVariance.ConductorSieve
