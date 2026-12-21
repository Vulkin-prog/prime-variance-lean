module

public import PrimeVariance.BadSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds and convergence of the normalized factors over any finite set of primes -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}
variable {σ τ : Equiv.Perm (Fin k)}
variable {ι : Type*} {δ : ℝ} {a₁ a₂ b₁ b₂ z t : ℂ}
variable {m : ℕ} [NeZero m] {V : Box k} {i j : Fin k}
variable {S : Finset Nat.Primes} {α ε : ℝ}

def regularCost (k : ℕ) := Real.exp (∑' p : Nat.Primes, goodCost k * radius p^3)

theorem one_le_regularCost (k : ℕ) : 1 ≤ regularCost k := by
  refine Real.one_le_exp_iff.mpr (tsum_nonneg (fun p => ?_))
  unfold goodCost invCost radius
  positivity

theorem good_product_bound (hH : 0 < H) (hd : ∀ p ∈ S, ¬ (p:ℕ) ∣ q)
    (hm : 2 < m) (hn : 2 ≤ n) (V : Box k) :
    ‖primeBlock S m q n H V‖ ≤ regularCost k := by
  apply (prod_bound S (fun p => correction m q p n H V)).trans
  apply Real.exp_le_exp.mpr
  apply le_trans _ ((good_summable k).sum_le_tsum S (fun p _ => ?_))
  · exact sum_le_sum (fun p hp => good_bound hm p.2.two_le (hd p hp) hH hn V)
  · unfold goodCost invCost radius; positivity

theorem good_product_limit {l : Filter ι} {h : ι → ℝ} {M N Q : ι → ℕ} [∀ i, NeZero (M i)]
    {U : ι → Finset Nat.Primes} (hh : Tendsto h l atTop) (hn : Tendsto N l atTop)
    (hr : ∀ᶠ i in l, 2 < M i ∧ ∀ p ∈ U i, ¬ (p:ℕ) ∣ Q i)
    (σ : Equiv.Perm (Fin k)) (V : Box k) :
    Tendsto (fun i => primeBlock (U i) (M i) (Q i) (N i) (h i) (chart (h i) σ V))
      l (𝓝 1) := by
  let f (i : ι) (p : Nat.Primes) :=
    ‖correction (M i) (Q i) p (N i) (h i) (chart (h i) σ V) - 1‖
  let g (i : ι) (p : Nat.Primes) := if p ∈ U i then f i p else 0
  have he (p : Nat.Primes) : Tendsto (fun i => g i p) l (𝓝 0) := by
    have hu : Tendsto (fun i => f i p) l (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (matched_limit (M := M) (Q := Q) p.2.two_le hh hn σ V)
    exact squeeze_zero (fun i => by unfold g f; split <;> simp)
      (fun i => by unfold g f; split <;> simp) hu
  have hg : ∀ᶠ i in l, ∀ p : Nat.Primes, ‖g i p‖ ≤ goodCost k * radius p^3 := by
    filter_upwards [hr,hh.eventually (eventually_gt_atTop 0),
      hn.eventually (eventually_ge_atTop 2)] with i hi hi' hi'' p
    by_cases hp : p ∈ U i
    · simp only [g,ite_eq_left hp,f,norm_norm]
      exact good_bound hi.1 p.2.two_le (hi.2 p hp) hi' hi'' _
    · simp only [g,ite_eq_right hp,norm_zero]
      unfold goodCost invCost radius; positivity
  have hw := tendsto_tsum_of_dominated_convergence (g := fun _ => 0) (good_summable k) he hg
  have hc (i : ι) : ∑' p, g i p = ∑ p ∈ U i, f i p := by
    rw [tsum_eq_sum (s := U i) (fun p hp => by simp [g,hp])]
    exact sum_congr rfl fun p hp => by simp [g,hp]
  simp only [hc,tsum_zero] at hw
  have ht := hw.rexp.sub_const 1
  rw [Real.exp_zero,sub_self] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun i => prod_error (U i)
    (fun p => correction (M i) (Q i) p (N i) (h i) (chart (h i) σ V))) ht

def dividesPart (q : ℕ) (S : Finset Nat.Primes) := S.filter fun p : Nat.Primes => (p:ℕ) ∣ q
def coprimePart (q : ℕ) (S : Finset Nat.Primes) := S.filter fun p : Nat.Primes => ¬ (p:ℕ) ∣ q

theorem primeBlock_split (S : Finset Nat.Primes) (m q n : ℕ) [NeZero m] (H : ℝ) (V : Box k) :
    primeBlock S m q n H V = primeBlock (dividesPart q S) m q n H V *
      primeBlock (coprimePart q S) m q n H V := by
  unfold primeBlock dividesPart coprimePart
  rw [prod_filter_mul_prod_filter_not]

theorem finite_bound (h : DivisorRange q X H α) (S : Finset Nat.Primes)
    (hm : 2 < m) (hn : 2 ≤ n) (σ : Equiv.Perm (Fin k)) (V : Box k) :
    ‖primeBlock S m q n H (chart H σ V)‖ ≤ badCost k α * regularCost k * √(volumeSize V) := by
  rw [primeBlock_split,norm_mul]
  have hb := bad_product_bound h (S := dividesPart q S) (fun _ hp => (mem_filter.mp hp).2) m n σ V
  have hg := good_product_bound (q := q) (S := coprimePart q S) h.height
    (fun _ hp => (mem_filter.mp hp).2) hm hn (chart H σ V)
  exact (mul_le_mul hb hg (norm_nonneg _) ((norm_nonneg _).trans hb)).trans_eq (by ring)



theorem finite_limit {l : Filter ι} {h x : ι → ℝ} {M N Q : ι → ℕ} [∀ i, NeZero (M i)]
    (U : ι → Finset Nat.Primes) (hh : Tendsto h l atTop) (hn : Tendsto N l atTop)
    (hr : ∀ᶠ i in l, DivisorRange (Q i) (x i) (h i) α ∧ 2 < M i)
    (σ : Equiv.Perm (Fin k)) (V : Box k) :
    Tendsto (fun i => primeBlock (U i) (M i) (Q i) (N i) (h i) (chart (h i) σ V))
      l (𝓝 1) := by
  have hb := bad_product_limit (M := M) (N := N) (Q := Q) (α := α) (x := x)
    (U := fun i => dividesPart (Q i) (U i)) hh
    (hr.mono (fun _ hi => ⟨hi.1,fun _ hp => (mem_filter.mp hp).2⟩)) σ V
  have hg := good_product_limit (M := M) (Q := Q)
    (U := fun i => coprimePart (Q i) (U i)) hh hn
    (hr.mono (fun _ hi => ⟨hi.2,fun _ hp => (mem_filter.mp hp).2⟩)) σ V
  have he := hb.mul hg
  rw [mul_one] at he
  simp_rw [← primeBlock_split] at he
  exact he

end Gaussian

end
end PrimeVariance
