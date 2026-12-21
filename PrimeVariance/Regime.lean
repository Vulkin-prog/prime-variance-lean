module

public import PrimeVariance.Remainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform scales for one block of moduli -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

namespace Exc

open scoped SchwartzMap
variable {X K P₀ P Q R H : ℝ} {a e u t h N j r d q : ℕ} {S U I : Finset ℕ}
  {b : ℕ → ℂ} {f : ℝ → ℂ} {Φ : 𝓢(ℝ, ℂ)} {c p : Sign}

/-- The gap to either end of the band in the exceptional set argument. -/
structure Regime (X K Q P₀ P : ℝ) : Prop where
  large : 64 ≤ K
  start : 0 < Q
  stop : Q ≤ X
  low : X/Q*K^16 ≤ P₀
  ordered : P₀ ≤ P
  high : P*K^16 ≤ Q

def stepLength (X Q : ℝ) (d : ℕ) := 4*X*d/Q
def factorLength (Q : ℝ) (d : ℕ) := 2*Q/d

namespace Regime
variable (g : Regime X K Q P₀ P)
include g

theorem one : 1 ≤ K := by linarith [g.large]
theorem Kpos : 0 < K := zero_lt_one.trans_le g.one
theorem Xpos : 0 < X := g.start.trans_le g.stop
theorem P₀one : 1 ≤ P₀ :=
  (one_le_mul_of_one_le_of_one_le ((one_le_div g.start).mpr g.stop) (one_le_pow₀ g.one)).trans g.low
theorem Pone : 1 ≤ P := g.P₀one.trans g.ordered
theorem Ppos : 0 < P := zero_lt_one.trans_le g.Pone
theorem Ple : P ≤ Q := (le_mul_of_one_le_right g.Ppos.le (one_le_pow₀ g.one)).trans g.high
theorem Qlarge : K^16 ≤ Q := (le_mul_of_one_le_left
    (by have := g.Kpos; positivity) g.Pone).trans g.high
theorem height : 2 ≤ X :=
  (show 2 ≤ K by linarith [g.large]).trans
    ((le_self_pow₀ g.one (by decide : 16 ≠ 0)).trans (g.Qlarge.trans g.stop))

theorem step_one (hd : 0 < d) : 1 ≤ stepLength X Q d := by
  have hx := g.Xpos
  have hh : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [stepLength,one_le_div g.start]
  exact g.stop.trans ((by linarith : X ≤ 4*X).trans (le_mul_of_one_le_right (by positivity) hh))

theorem rect (hd : 0 < d) : factorLength Q d * stepLength X Q d = 8*X := by
  have hq := g.start
  unfold factorLength stepLength
  field_simp
  ring

theorem shift_range (hr : 0 < r) (hd : 0 < d) (hu : (r:ℝ) ≤ factorLength Q d) :
    ShiftRange (2*X) r (shiftsBox (stepLength X Q d)) := by
  have hh := zero_lt_one.trans_le (g.step_one hd)
  refine ⟨hr,fun h => ((box_mem hh.le).mp h).1 rfl,?_⟩
  intro k hk
  have ht := ((box_mem hh.le).mp hk).2
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,mul_comm]
  apply (mul_le_mul hu ht (by positivity) ((Nat.cast_nonneg _).trans hu)).trans
  rw [g.rect hd]
  nlinarith [g.height]
end Regime

theorem factor_one (hd : 0 < d) (hl : (d:ℝ) ≤ 2*Q) : 1 ≤ factorLength Q d :=
  (one_le_div (by positivity : 0 < (d:ℝ))).mpr hl

/-- Smoothness and arithmetic inputs independent of the block of moduli. -/
structure Inputs (X K : ℝ) (f : ℝ → ℂ) (Φ : 𝓢(ℝ, ℂ)) : Prop where
  control : Bounds (2*X) K
  prime : SharpTwists (2*X) (Real.sqrt X*K)
  bv : BoundedVariationOn f (Set.Icc 0 2)
  rad : radius f 2 ≤ K
  cut : Cutoff Φ 2
  size : cutoffSize Φ ≤ K
  smooth : ∃ C, SmoothSize Φ C ∧ 4*radius f 2*C ≤ K

theorem inputs_range (hu : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hΦ : Cutoff Φ 2) {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ X : ℝ in atTop, Inputs X (X^κ) f Φ := by
  obtain ⟨C,hC⟩ := smooth_size Φ
  have ht := tendsto_rpow_atTop hk
  filter_upwards [bounds_twice hk,hu κ hk, ht.eventually (eventually_ge_atTop (radius f 2)),
    ht.eventually (eventually_ge_atTop (cutoffSize Φ)),
    ht.eventually (eventually_ge_atTop (4*radius f 2*C))] with X hc hp hr hs he
  exact ⟨hc,hp,hf,hr,hΦ,hs,C,hC,he⟩


theorem Inputs.data (h : Inputs X K f Φ) (hi : Support I b P₀ P K) (g : Regime X K Q P₀ P)
    (hd : 0 < d) (hdQ : (d:ℝ) ≤ 2*Q) :
    Data (2*X) K P₀ P (2*(Real.sqrt X*K)) X (factorLength Q d) (stepLength X Q d)
      ⌊2*X⌋₊ I b (sample f 0 X) Φ := by
  have hx := g.Xpos
  have hk := g.Kpos
  have hg := full_grid (show 1 ≤ X by linarith [g.height])
  have he : Ioc 0 ⌊2*X⌋₊ = Icc 1 ⌊2*X⌋₊ := by ext; simp; omega
  have ht := hg.samples h.bv
  rw [Nat.floor_zero,zero_add] at ht
  have hp := h.prime.prefixes (o := 0) (p := ⌊2*X⌋₊) (by rw [he]; exact within_initial _)
  rw [he] at hp
  obtain ⟨C,hC,hc⟩ := h.smooth
  refine ⟨h.control,hp,hi,zero_lt_one.trans_le g.P₀one,g.Ppos.le,
    g.Ple.trans (g.stop.trans (by linarith)),factor_one hd hdQ,g.step_one hd,hx,(g.rect hd).le,
    Nat.floor_le (by positivity),⟨_,_,ht,hC,hc⟩,h.size,?_⟩
  apply le_trans (b := ∑ _n ∈ Icc 1 ⌊2*X⌋₊, K^2)
  · apply sum_le_sum
    intro n hn
    obtain ⟨hn₀,hnX⟩ := within_initial (2*X) n hn
    rw [mangoldt_norm,sq]
    exact mul_le_mul (h.control.vonMangoldt_le hn₀ hnX)
      ((ht.sup n (he.symm ▸ hn)).trans h.rad) (norm_nonneg _) hk.le
  · rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (sq_nonneg _)

/-- The same set of shifts works for every r in the block with a fixed d. -/
theorem box_covers (hx : 1 ≤ X) (hQ : 0 < Q) (hd : 0 < d) (_hr : 0 < r)
    (hq : Q ≤ (d:ℝ)*r) (hΦ : Cutoff Φ 2) {n : ℕ} (hn : n ∈ initial (2*X)) (c : Sign) :
    Covers (shiftsBox (stepLength X Q d)) (orient c n) r (translate Φ 0 X) := by
  intro k hk hw
  obtain ⟨hl,hu⟩ := (full_grid hx).loc hΦ hw
  have hn' := (within_initial _ _ hn).2
  have hb : (k.natAbs:ℝ)*r ≤ 4*X := by
    rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs,
      ← Nat.abs_cast (R := ℝ) r,← abs_mul,abs_le]
    cases c <;> simp only [orient,Int.cast_add,Int.cast_mul,Int.cast_natCast,
      Int.cast_neg] at hl hu <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [box_mem (by unfold stepLength; positivity),stepLength,le_div_iff₀ hQ]
  refine ⟨hk,(mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (k.natAbs:ℝ))).trans ?_⟩
  rw [mul_comm (d:ℝ) _,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (by positivity)



end Exc

end Mixed

end
end PrimeVariance
