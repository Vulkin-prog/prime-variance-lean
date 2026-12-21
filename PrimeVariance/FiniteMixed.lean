module

public import PrimeVariance.ConductorBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite mixed estimate from a bound on twisted prefixes -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

/-- The window, the covering and variation for a fixed choice of shift sign. -/
structure ShiftData (X K M : ℝ) (N : Finset ℕ) (f : ℕ → ℂ) (W : ℤ → ℂ)
    (c : Sign) (r : ℕ) (T : Finset ℤ) : Prop where
  range : ShiftRange X r T
  window : Window T M
  covers : ∀ n ∈ N, Covers T (orient c n) r W
  layers : Layers N T (joint c r f W) K

/-- Finite data shared by the initial and translated intervals. -/
structure Scheme (q : ℕ) (X K M L : ℝ) (N : Finset ℕ) (f : ℕ → ℂ) (W : ℤ → ℂ) : Prop where
  bounds : Bounds X K
  modulus : (q : ℝ) ≤ X
  scale : 0 ≤ M
  indices : Within N X
  weight : ∀ n ∈ N, ‖f n‖ ≤ K
  mass : (∑ n ∈ N, ‖mangoldtWeight f n‖) ≤ L
  smooth : ∀ m, ‖W m‖ ≤ K
  finite : FiniteWeight W
  negative : ∀ n ∈ N, W (-(n : ℤ)) = 0
  shifts : ∀ c r, r ∈ q.divisors → ∃ T, ShiftData X K ((↑(q/r) : ℝ)*M) N f W c r T

def discrepancy (q : ℕ) (σ : Sign) (N : Finset ℕ) (f : ℕ → ℂ) (W : ℤ → ℂ)
    (I : Finset ℕ) (b : ℕ → ℂ) : ℂ :=
  let D := fun m => W m * testWeight I b m
  paired q σ N (mangoldtWeight f) D - (family q σ).card * signal N (mangoldtWeight f) D

variable {X B K M L P₀ P : ℝ} {e u a s t r q : ℕ} {I N : Finset ℕ}
  {b f : ℕ → ℂ} {W : ℤ → ℂ} {c : Sign} {T : Finset ℤ}

theorem mangoldt_norm (f : ℕ → ℂ) (n : ℕ) :
    ‖mangoldtWeight f n‖ = Λ n * ‖f n‖ := by
  rw [mangoldtWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]

/-- The dependence on the height X enters only through K, B and the last two
diagonal correction terms, combined here into a single error. -/
theorem finite_mixed [NeZero q] (σ : Sign) (h : Scheme q X K M L N f W)
    (hI : Support I b P₀ P K) (h₀ : 0 < P₀) (hMP : M ≤ P) (hPX : P ≤ X)
    (hp : PrimeEstimate N X B) :
    ‖discrepancy q σ N f W I b‖ ≤ q *
      (K ^ 10 * P * M + K ^ 11 * L * (M/P₀) + 12 * K ^ 10 * B * P * Real.sqrt M) +
        2 * X * K ^ 6 := by
  have hK := h.bounds.pos
  have hB := hp.nonneg
  have hM := h.scale
  have hP := hM.trans hMP
  have hL := (sum_nonneg (fun _ _ => norm_nonneg _)).trans h.mass
  choose! U hU using h.shifts
  have ha (n : ℕ) (hn : n ∈ N) : ‖mangoldtWeight f n‖ ≤ Λ n * K := by
    rw [mangoldt_norm]
    exact mul_le_mul_of_nonneg_left (h.weight n hn) vonMangoldt_nonneg
  let R := K ^ 2 * (L * M * (K ^ 7 / P₀) + 6 * B * K ^ 6 * (2 * P * Real.sqrt M))
  refine (reduction σ h.bounds h.modulus hI hP hPX h.indices ha h.smooth h.finite h.negative
    U (fun c r hr => (hU c r hr).range.nz)
    (fun c n hn r hr => (hU c r hr).covers n hn) hM
    (by unfold R; positivity : 0 ≤ R) (fun c r hr => (hU c r hr).window.card)
    ?_).trans_eq (by unfold R; ring)
  intro c r hr e he
  have heq := (Nat.dvd_of_mem_divisors he).trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hr))
  have heX := (Nat.cast_le.mpr (Nat.le_of_dvd (NeZero.pos q) heq)).trans h.modulus
  obtain ⟨hr',hw,_,hl⟩ := hU c r hr
  apply (conductor_total h.bounds hI h₀ hP hPX (Nat.pos_of_mem_divisors he) heX hr'
    h.smooth hp hw hl h.mass).trans
  have hd : (1 : ℝ) ≤ (↑(q/r) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2
  have hs := squeeze_sieve hd hM hMP
  refine le_trans (b := K ^ 2 * (L * ((↑(q/r) : ℝ)*M) * (K ^ 7 / P₀) +
    6 * B * K ^ 6 * (2 * (↑(q/r) : ℝ)*P*Real.sqrt M))) ?_ ?_
  · gcongr
  · exact le_of_eq (by unfold R; ring)

end Mixed

end
end PrimeVariance
