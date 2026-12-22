module

public import ProofNotes.ExactMain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Controlling the error up to every exponent below half the margin -/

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

open AtOne DirichletCharacter
variable {k : ℕ}

theorem character_cost (hη : 0 < η) :
    ∀ᶠ Z : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      Z ≤ 2*q*(Real.log Z)^(1-ρ) → (q:ℝ) ≤ Z → q%4 ≠ 2 → ∀ σ, 0 < (family q σ).card →
        Z ≤ 16*(family q σ).card*(Real.log Z)^η*(Real.log Z)^η*(Real.log Z)^(1-ρ) := by
  filter_upwards [totient_saving hη zero_lt_one,eventually_gt_atTop (1:ℝ)]
    with Z ht hz q hq hl hu h4 σ hm
  have hh := ht hu
  rw [one_mul] at hh
  have hL := Real.log_pos hz
  have h := (parity_size h4 hm).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) (by norm_num))
      (by positivity))
  linarith only [hl,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (Real.log Z)^(1-ρ))]

theorem sieve_error (hc : 0 < C) (k : ℕ) (hk : κ+κ < ρ) (he : 0 < ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      Z ≤ 2*q*(Real.log Z)^(1-ρ) → (q:ℝ) ≤ Z → q%4 ≠ 2 → ∀ σ, 0 < (family q σ).card →
      ∀ B : ℝ, ((Real.log Z)^κ*Real.exp 2)^2 *
        (2^(bottom q k).card*(B^2*C*Z^2*(1+Real.log (Real.log Z)))) ≤
        ε*B^2*(Z*Real.log Z)*(family q σ).card := by
  let η := (ρ-(κ+κ))/4
  have hη : 0 < η := by unfold η; linarith
  let A := 16*(Real.exp 2)^2*2^(k+1)*C
  have hv : κ+κ+η+η+η+(1-ρ) < 1 := by unfold η; linarith
  filter_upwards [character_cost (ρ := ρ) hη,Real.tendsto_log_atTop.eventually
    (Endpoints.log_cost hη zero_lt_one),Real.tendsto_log_atTop.eventually
    (Unweighted.small_power (B := A) hv he),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop 1]
    with Z hm ht hs hl hz q hq hu hw h4 σ hσ B
  have hp := Real.log_pos hz
  have hn := Real.log_nonneg hl
  have h₀ := zero_lt_one.trans hz
  have hh := hm hu hw h4 σ hσ
  rw [one_mul] at ht
  simp only [Real.rpow_add hp] at hs
  have hi : (2:ℝ)^(bottom q k).card ≤ 2^(k+1) :=
    pow_le_pow_right₀ (by norm_num) (bottom_size q k)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul hi
    (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity) (by positivity))
    (sq_nonneg _)).trans
  have hj := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ ((Real.log Z)^κ*Real.exp 2)^2*2^(k+1)*B^2*C*Z*(Real.log Z)^η)
  unfold A at hs
  linarith only [hj,mul_le_mul_of_nonneg_right hs
    (by positivity : 0 ≤ B^2*Z*(family q σ).card)]

theorem finish_square {K : ℝ} (hm : 0 < M) (hG : 1 ≤ H) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (h : N*H^2 ≤ B*D*E*H + T)
    (h₁ : B*E ≤ C*M*H) (h₂ : T ≤ K*M) :
    N/M ≤ C*D+K := by
  rw [div_le_iff₀ hm]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (zero_lt_one.trans_le hG))
  apply h.trans
  rw [add_mul,add_mul]
  have hp := zero_le_one.trans hG
  refine add_le_add ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hD hp)]
  · exact h₂.trans (le_mul_of_one_le_right (mul_nonneg hK hm.le) (one_le_pow₀ hG))

/-- The diagonal coefficient can be taken arbitrarily close to 4/ρ.
The assertion is uniform in the starting point and the prime weights. -/
theorem signed_energy (hr : 0 < ρ) (hr' : ρ ≤ 1) (hD : 4/ρ < D) (he : 0 < ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ {x B : ℝ} {g : ℕ → ℝ} {z : ℕ → ℂ},
      Endpoints.Window x Z → allowed (x+Z) (interval x Z) g → (∀ n ∈ interval x Z, ‖z n‖ ≤ B*g n) →
      ∀ {q : ℕ} [NeZero q], Z ≤ 2*q*(Real.log Z)^(1-ρ) → (q:ℝ) ≤ Z → q%4 ≠ 2 →
      ∀ σ, 0 < (family q σ).card →
        mean q σ (fun χ => ‖evalSum (interval x Z) z χ‖^2) ≤
          D*Endpoints.diagonal q (interval x Z) z + ε*B^2*(Z*Real.log Z) := by
  have hp : 0 < D := lt_trans (by positivity) hD
  have hk : 2/D < ρ/2 := by rw [div_lt_iff₀ hp]; linarith [(div_lt_iff₀ hr).mp hD]
  obtain ⟨κ,h₁,h₂⟩ := exists_between hk
  have hκ : 0 < κ := lt_trans (by positivity) h₁
  have hai : κ ≤ 1 := by linarith
  obtain ⟨k,hk⟩ := uniform_coefficient (D := D) hκ hai (by linarith [(div_lt_iff₀ hp).mp h₁])
  obtain ⟨C,hC,h⟩ := signed_levels
  filter_upwards [h,hk,sieve_error hC k (show κ+κ < ρ by linarith) he,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with Z hs hm hu hL x B g z t hw hz q hq hlo hhi h4 σ hσ
  have h₀ := zero_lt_one.trans t.lt
  have hi := Real.log_pos t.lt
  have hj := Real.log_nonneg hL
  have hh : Z ≤ 2*q*Real.log Z :=
    hlo.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hL
      (show 1-ρ ≤ 1 by linarith)).trans_eq (Real.rpow_one _)) (by positivity))
  have hl := hm hh hhi h4 σ hσ
  have hg := hu hlo hhi h4 σ hσ B
  have hx := (half_pos' q).le
  have hd : 0 ≤ Endpoints.diagonal q (interval x Z) z := sum_nonneg fun _ _ => sq_nonneg _
  have ht : family q σ ⊆ allSigns q σ :=
    fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have hR := Real.one_le_rpow hL hκ.le
  have hv := finite_sifting ht
    (fun χ hχ => primitive_missing χ (mem_filter.mp hχ).1)
    (fun _ _ => sq_nonneg _) (primes_of q) (cost_bounds q) (mul_nonneg hx hd) (by positivity)
    (hs t hw hz q hhi σ) (zero_le_one.trans hR) (bottom_sub q k)
  exact finish_square (Nat.cast_pos.mpr hσ)
    (mass_one 0 (subprimes (primes_of q) (top_sub q k)) hR) hd (by positivity) hv hl hg

end
end PrimeVariance.ConductorSieve
