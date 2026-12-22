module

public import ProofNotes.DivisorDrift
public import PrimeVariance.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # How small can the primitive proportion be? -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Pairs
@[expose] public section

open BandOverlap

variable {X Y α δ ε η C : ℝ} {q p : ℕ}

/-- Squaring forces the exact local ratio φ*(q²)/φ(q²) = φ(q)/q. -/
theorem square_count (q : ℕ) : phiStar (q^2) = (q.totient : ℤ)^2 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    cases n with
    | zero => simp
    | succ k =>
      rw [← pow_mul,show (k+1)*2 = k*2+2 by omega,phiStar_prime_pow hp,
        Nat.totient_prime_pow_succ hp]
      push_cast [Nat.cast_sub hp.one_lt.le]
      ring
  | coprime a b _ _ h ha hb =>
    rw [mul_pow,phiStar_multiplicative.map_mul_of_coprime ((h.pow_left 2).pow_right 2),ha,hb,
      Nat.totient_mul h,Nat.cast_mul,mul_pow]

theorem square_ratio (q : ℕ) [NeZero q] :
    ((primitive (q^2)).card:ℝ) / (q^2).totient = dens q := by
  have he : ((primitive (q^2)).card:ℝ) = (q.totient:ℝ)^2 := by
    have h := square_count q
    rw [phiStar_eq_card] at h
    exact_mod_cast h
  have ht : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hq := NeZero.pos q
  rw [he,show (q^2).totient = q*q.totient by rw [sq,Nat.totient_mul_of_dvd (dvd_refl q)],
    Nat.cast_mul,BandOverlap.dens]
  field_simp

theorem factorial_mass (n : ℕ) :
    bandMass (band 1 n) ≤ total n.factorial := by
  have hf := Nat.factorial_pos n
  let : NeZero n.factorial := ⟨hf.ne'⟩
  rw [total,← local_mass]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro d hd
  obtain ⟨⟨hl,hu⟩,hs⟩ := (mem_band (by positivity) d).mp hd
  exact mem_locals.mpr ⟨Nat.dvd_factorial (by exact_mod_cast hl) (by exact_mod_cast hu),hf.ne',hs⟩

theorem square_admissible (q : ℕ) : q^2 % 4 ≠ 2 := by
  rw [Nat.pow_mod]
  have h : q%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases q%4 <;> decide

/-- Along the explicit admissible sequence q = (n!)², the proportion of
primitive characters among all characters tends to zero. -/
theorem factorial_ratio :
    Tendsto (fun n : ℕ => ((primitive (n.factorial^2)).card:ℝ) /
      (n.factorial^2).totient) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := band_asymptotic
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hlim : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),hlim.eventually (eventually_gt_atTop (C+1/ε))]
    with n hn hl
  have ha := Nat.factorial_pos n
  let : NeZero n.factorial := ⟨ha.ne'⟩
  have hb := (abs_le.mp (h le_rfl (show (1:ℝ) ≤ n by exact_mod_cast hn))).1
  rw [div_one] at hb
  have ht : 1/ε < total n.factorial := by linarith [factorial_mass n]
  have hp := lt_trans (by positivity : 0 < 1/ε) ht
  rw [Real.dist_eq,sub_zero,square_ratio,abs_of_nonneg (dens_nonneg _)]
  apply lt_of_mul_lt_mul_right _ hp.le
  rw [cancel]
  rw [div_lt_iff₀ he,mul_comm] at ht
  exact ht

theorem factorial_moduli :
    Tendsto (fun n : ℕ => n.factorial^2) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => n) ?_ tendsto_id
  exact fun n => (Nat.self_le_factorial n).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)

/-- A cutoff at twice the mean logarithm leaves at least half the mass.
This is the same distribution on common factors as in the sharp test. -/
theorem small_divisors (q : ℕ) [NeZero q] (ha : 0 < α)
    (h : dens q * volume q (fun a => Real.log a) ≤ α) :
    total q ≤ 2 * bandMass (band 1 (Real.exp (2*α))) := by
  let S := (locals q).filter (fun a : ℕ => (a:ℝ) ≤ Real.exp (2*α))
  have hs : S ⊆ band 1 (Real.exp (2*α)) := by
    intro a ha'
    obtain ⟨hl,hu⟩ := mem_filter.mp ha'
    exact (mem_band (by positivity) a).mpr ⟨⟨by exact_mod_cast pos hl,hu⟩,
      (mem_locals.mp hl).2.2⟩
  have hv : volume q (fun a => Real.log a) ≤ α * total q := by
    have hu := mul_le_mul_of_nonneg_right h (show 0 ≤ total q by unfold total; positivity)
    rwa [mul_right_comm,cancel,one_mul] at hu
  have hk : 2*α*total q ≤ volume q (fun a => Real.log a) + 2*α*bandMass S := by
    have hl : (∑ a ∈ locals q, wt a) = total q := local_mass q
    rw [← hl,volume,bandMass,Finset.sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun a ham => ?_
    have hp : (1:ℝ) ≤ a := by exact_mod_cast pos ham
    have hw := wt_nonneg a
    split_ifs with he
    · change 2*α*wt a ≤ wt a * Real.log a + 2*α*wt a
      exact le_add_of_nonneg_left (mul_nonneg hw (Real.log_nonneg hp))
    · rw [mul_zero,add_zero,mul_comm (wt a)]
      exact mul_le_mul_of_nonneg_right ((Real.lt_log_iff_exp_lt
        (zero_lt_one.trans_le hp)).mpr (lt_of_not_ge he)).le hw
  have hu : bandMass S ≤ bandMass (band 1 (Real.exp (2*α))) :=
    sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
  apply le_of_mul_le_mul_left _ ha
  linarith

theorem totient_bound : ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ Real.log X →
    ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X →
      (q:ℝ) / q.totient ≤ C + 4 * Real.log (Real.log X) := by
  obtain ⟨C,hC,h⟩ := band_asymptotic
  refine ⟨2*C+8,by linarith,?_⟩
  intro X hx q _ hq
  let α := 2 + Real.log (Real.log X)
  have ha : 0 < α := by unfold α; linarith [Real.log_nonneg hx]
  have hb := small_divisors q ha (average_log_le hq hx)
  have ht := (abs_le.mp (h le_rfl (Real.one_le_exp (show 0 ≤ 2*α by positivity)))).2
  rw [div_one,Real.log_exp] at ht
  change total q ≤ _
  dsimp only [α] at *
  linarith

end
end PrimeVariance.Pairs
