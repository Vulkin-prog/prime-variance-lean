module

public import PrimeVariance.Poisson
public import PrimeVariance.Divisors
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ramanujan sums and coprimality projection -/

open Finset ArithmeticFunction
open scoped Moebius Classical
noncomputable section
namespace PrimeVariance
@[expose] public section

/-- Inclusion-exclusion over a fixed positive modulus. -/
theorem moebius_coprime {q : ℕ} (hq : q ≠ 0) (n : ℕ) {R : Type*} [CommRing R] :
    (∑ b ∈ q.divisors with b ∣ n, (moebius b : R)) =
       if n.Coprime q then 1 else 0 := by
  have he : q.divisors.filter (fun b => b ∣ n) = (n.gcd q).divisors := by
    ext b
    simp [Nat.mem_divisors, hq, Nat.dvd_gcd_iff, and_comm]
  rw [he]
  have h := coe_mul_zeta_apply (x := n.gcd q) (f := (moebius : ArithmeticFunction R))
  rw [coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply] at h
  simpa only [intCoe_apply, Nat.coprime_iff_gcd_eq_one] using h.symm

/-- The arithmetic form of the Ramanujan sum, defined also at negative arguments. -/
def ramanujan (l : ℕ) (n : ℤ) : ℂ :=
  ∑ d ∈ l.divisors with d ∣ n.natAbs, (d : ℂ) * moebius (l / d)

theorem ramanujan_gcd {l : ℕ} (hl : l ≠ 0) (n : ℤ) :
    ramanujan l n = ∑ d ∈ (l.gcd n.natAbs).divisors, (d : ℂ) * moebius (l / d) := by
  unfold ramanujan
  congr 1
  ext d
  simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hl]

theorem ramanujan_unit {l : ℕ} (hl : l ≠ 0) {n : ℤ} (hc : l.Coprime n.natAbs) :
    ramanujan l n = moebius l := by
  rw [ramanujan_gcd hl, hc.gcd_eq_one]
  simp

/-- Only the factor prime to n contributes a Möbius sign. -/
theorem ramanujan_split {a d : ℕ} (ha : a ≠ 0) (hd : d ≠ 0)
    (had : a.Coprime d) {n : ℤ} (hc : a.Coprime n.natAbs) :
    ramanujan (a * d) n = moebius a * ramanujan d n := by
  rw [ramanujan_gcd (mul_ne_zero ha hd), hc.gcd_mul_left_cancel d, ramanujan_gcd hd, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hbd := (Nat.dvd_of_mem_divisors hb).trans (Nat.gcd_dvd_left d n.natAbs)
  have he : a.Coprime (d / b) := had.coprime_dvd_right (Nat.div_dvd_of_dvd hbd)
  rw [Nat.mul_div_assoc _ hbd, isMultiplicative_moebius.map_mul_of_coprime he, Int.cast_mul]
  ring

theorem phase_complete {d : ℕ} (hd : 0 < d) (n : ℤ) :
    ∑ b ∈ range d, phase (b * (n / (d : ℝ))) =
      if (d : ℤ) ∣ n then (d : ℂ) else 0 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [phase_sum (N := d) (x := n / d) ⟨n, mul_div_cancel₀ _ hd'.ne'⟩]
  have he : phase (n / (d : ℝ)) = 1 ↔ (d : ℤ) ∣ n := by
    rw [phase_eq_one]
    constructor
    · rintro ⟨k,h⟩
      rw [div_eq_iff hd'.ne', mul_comm] at h
      exact ⟨k, by exact_mod_cast h⟩
    · rintro ⟨k,rfl⟩
      exact ⟨k, by rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ hd'.ne']⟩
  simp only [he]

theorem sum_multiples_range {R : Type*} [AddCommMonoid R] {l d : ℕ} (hl : 0 < l)
    (hd : d ∣ l) (f : ℕ → R) :
    ∑ a ∈ range l with d ∣ a, f a = ∑ b ∈ range (l / d), f (d * b) := by
  have hd0 := Nat.pos_of_dvd_of_pos hd hl
  symm
  refine sum_bij (fun b _ => d * b) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b hb
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hd0).trans_eq
      (Nat.mul_div_cancel' hd)), dvd_mul_right _ _⟩
  · intro b _ b' _ he
    exact Nat.eq_of_mul_eq_mul_left hd0 he
  · intro a ha
    obtain ⟨hlt,⟨b,rfl⟩⟩ := mem_filter.mp ha
    exact ⟨b,mem_range.mpr ((Nat.mul_lt_mul_left hd0).mp
      ((mem_range.mp hlt).trans_eq (Nat.mul_div_cancel' hd).symm)),rfl⟩

/-- Agreement with the additive definition in §2 on every positive modulus. -/
theorem ramanujan_eq_phase {l : ℕ} (hl : 0 < l) (n : ℤ) :
    ramanujan l n = ∑ a ∈ range l with a.Coprime l, phase (a * (n / (l : ℝ))) := by
  have hl' : l ≠ 0 := hl.ne'
  symm
  calc
    _ = ∑ a ∈ range l, (∑ b ∈ l.divisors with b ∣ a, (moebius b : ℂ)) *
          phase (a * (n / (l : ℝ))) := by
      simp only [moebius_coprime hl', ite_mul, one_mul, zero_mul, sum_filter]
    _ = ∑ b ∈ l.divisors, (moebius b : ℂ) *
          ∑ a ∈ range l with b ∣ a, phase (a * (n / (l : ℝ))) := by
      simp only [sum_filter, sum_mul, ite_mul, zero_mul, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
    _ = _ := by
      rw [ramanujan, sum_filter, ← Nat.sum_div_divisors l (fun d : ℕ =>
        if d ∣ n.natAbs then (d : ℂ) * moebius (l / d) else 0)]
      refine sum_congr rfl fun b hb => ?_
      have hd := Nat.dvd_of_mem_divisors hb
      have hb₀ := Nat.pos_of_mem_divisors hb
      have hu : 0 < l / b := Nat.div_pos (Nat.le_of_dvd hl hd) hb₀
      rw [sum_multiples_range hl hd, Nat.div_div_self hd hl']
      have hx (a : ℕ) :
          ((b * a : ℕ) : ℝ) * (n / (l : ℝ)) = a * (n / ((l / b : ℕ) : ℝ)) := by
        have h : (b : ℝ) * ((l / b : ℕ) : ℝ) = l := by exact_mod_cast Nat.mul_div_cancel' hd
        rw [Nat.cast_mul]
        field_simp
        rw [← h]
        ring
      simp_rw [hx, phase_complete hu, Int.natCast_dvd]
      split <;> ring

theorem ramanujan_norm_le {l : ℕ} (hl : 0 < l) (n : ℤ) :
    ‖ramanujan l n‖ ≤ (l.totient : ℝ) := by
  rw [ramanujan_eq_phase hl]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [phase_norm, sum_const, nsmul_eq_mul, mul_one]
  rw [Nat.totient_eq_card_coprime]
  simp only [Nat.coprime_comm]

theorem int_char_unit {q : ℕ} {χ : DC q} {n : ℤ} (h : χ n ≠ 0) : n.natAbs.Coprime q := by
  have hc := (χ.apply_ne_zero_iff n).mp h
  simpa only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] using hc

theorem char_ramanujan_split {q a d : ℕ} (χ : DC q) (ha : a ≠ 0) (hd : d ≠ 0)
    (had : a.Coprime d) (haq : a ∣ q) (n : ℤ) :
    χ n * ramanujan (a * d) n = moebius a * (χ n * ramanujan d n) := by
  by_cases hn : χ n = 0
  · simp [hn]
  rw [ramanujan_split ha hd had (Nat.Coprime.coprime_dvd_left haq (int_char_unit hn).symm)]
  ring

theorem tsum_multiples {d : ℕ} (hd : d ≠ 0) (f : ℤ → ℂ) :
    ∑' n : ℤ, (if d ∣ n.natAbs then f n else 0) = ∑' k : ℤ, f (d * k) := by
  let g (n : ℤ) := if d ∣ n.natAbs then f n else 0
  have h : Function.Injective (fun k : ℤ => (d : ℤ) * k) :=
    fun _ _ he => mul_left_cancel₀ (by exact_mod_cast hd) he
  have hs : Function.support g ⊆ Set.range (fun k : ℤ => (d : ℤ) * k) := by
    intro n hn
    have hz : d ∣ n.natAbs := of_not_not fun h' => hn (ite_eq_right h')
    obtain ⟨k,hk⟩ := Int.natCast_dvd.mpr hz
    exact ⟨k,hk.symm⟩
  change (∑' n : ℤ, g n) = _
  rw [← h.tsum_eq hs]
  apply tsum_congr
  intro k
  exact ite_eq_left (Int.natCast_dvd.mp (dvd_mul_right _ _))

/-- Weighted inclusion-exclusion for integer sums with both signs. -/
theorem tsum_divisor_filter (l : ℕ) (g : ℕ → ℂ) (f : ℤ → ℂ) (hf : Summable f) :
    ∑' n : ℤ, (∑ d ∈ l.divisors with d ∣ n.natAbs, g d) * f n =
      ∑ d ∈ l.divisors, g d * ∑' k : ℤ, f (d * k) := by
  let t (d : ℕ) (n : ℤ) := g d * (if d ∣ n.natAbs then f n else 0)
  have ht (d : ℕ) (_ : d ∈ l.divisors) : Summable (t d) := by
    simpa only [t, Set.indicator, Set.mem_ofPred] using
      (hf.indicator {n : ℤ | d ∣ n.natAbs}).mul_left (g d)
  calc
    _ = ∑' n, ∑ d ∈ l.divisors, t d n := by
      exact tsum_congr fun n => by simp only [t, sum_filter, sum_mul, ite_mul, mul_ite, mul_zero,
        zero_mul]
    _ = _ := by
      rw [Summable.tsum_finsetSum ht]
      refine sum_congr rfl fun d hd => ?_
      unfold t
      rw [tsum_mul_left, tsum_multiples (Nat.pos_of_mem_divisors hd).ne']

theorem tsum_coprime {l : ℕ} (hl : l ≠ 0) (f : ℤ → ℂ) (hf : Summable f) :
    ∑' n : ℤ, (if n.natAbs.Coprime l then f n else 0) =
      ∑ d ∈ l.divisors, (moebius d : ℂ) * ∑' k : ℤ, f (d * k) := by
  simpa only [moebius_coprime hl, ite_mul, one_mul, zero_mul] using
    tsum_divisor_filter l (fun d => (moebius d : ℂ)) f hf

end
end PrimeVariance
