module

public import ProofNotes.ConductorWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A logarithm saved on the diagonal of the differences -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open Endpoints Mixed Unweighted
variable {x y : ℝ} {a₁ a₂ z : ℕ → ℂ} {g h : ℕ → ℝ} {S : Finset ℕ}

/-- The order on prefix sums is preserved by nonnegative decreasing weights. -/
theorem prefix_weight {u v w : ℕ → ℝ}
    (hs : ∀ j ≤ n, ∑ i ∈ Icc 1 j, u i ≤ ∑ i ∈ Icc 1 j, v i)
    (hw : ∀ i ∈ Icc 1 n, 0 ≤ w i)
    (ha : AntitoneOn w (Set.Icc 1 n)) :
    ∑ i ∈ Icc 1 n, u i*w i ≤ ∑ i ∈ Icc 1 n, v i*w i := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    let r := fun i => w i - w (n+1)
    have h := ih (w := r) (fun j hj => hs j (by omega))
      (fun i hi => by
        obtain ⟨hl,hu⟩ := mem_Icc.mp hi
        exact sub_nonneg.mpr (ha ⟨hl,by omega⟩ ⟨by omega,le_rfl⟩ (by omega)))
      (fun i hi j hj hij => sub_le_sub (ha
        ⟨hi.1,hi.2.trans (Nat.le_succ _)⟩ ⟨hj.1,hj.2.trans (Nat.le_succ _)⟩ hij) le_rfl)
    have he (f : ℕ → ℝ) :
        ∑ i ∈ Icc 1 (n+1), f i*w i =
          (∑ i ∈ Icc 1 n, f i*r i) + (∑ i ∈ Icc 1 (n+1), f i)*w (n+1) := by
      rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega) f]
      simp only [r,mul_sub,sum_sub_distrib,← sum_mul]
      ring
    rw [he,he]
    exact add_le_add h (mul_le_mul_of_nonneg_right (hs _ le_rfl)
      (hw _ (mem_Icc.mpr ⟨by omega,le_rfl⟩)))

theorem log_square_initial (hx : 1 ≤ X) :
    ∑ p ∈ initial X, (Real.log X-Real.log p)^2 ≤ 32 * X := by
  have hp := zero_lt_one.trans_le hx
  let f (n : ℕ) := √((n:ℝ)-1)
  have h1 : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff hp.le).mpr (by simpa using hx)
  calc
    _ ≤ 32*√X*∑ n ∈ initial X, (f (n+1)-f n) := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      obtain ⟨hl,hu⟩ := (Unweighted.in_initial hp.le n).mp hn
      have hh := Unweighted.log_increment (by exact_mod_cast hl : (1:ℝ) ≤ n) hu
      simpa only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using hh
    _ ≤ _ := by
      rw [initial,sum_Icc_sub h1 f]
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,sub_self,Real.sqrt_zero,sub_zero]
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hp.le))
        (by positivity : 0 ≤ 32*√X)).trans_eq (by
          rw [mul_assoc,← sq,Real.sq_sqrt hp.le])

theorem log_square_mangoldt (hy : 1 ≤ Y) :
    (∑ n ∈ initial Y, Λ n*(Real.log Y-Real.log n)^2) ≤ 256*Y := by
  let W := fun n : ℕ => (Real.log Y-Real.log n)^2
  have hp := zero_lt_one.trans_le hy
  have hs (j : ℕ) (_ : j ≤ ⌊Y⌋₊) : ∑ i ∈ Icc 1 j, Λ i ≤ ∑ _i ∈ Icc 1 j, (8:ℝ) := by
    have hh := Unweighted.initial_psi j
    rw [initial,Nat.floor_natCast] at hh
    rw [hh,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
    exact (Chebyshev.psi_le_const_mul_self (by positivity)).trans (by
      linarith only [mul_le_mul_of_nonneg_right (Real.log_le_self (by norm_num : (0:ℝ) ≤ 4))
        (Nat.cast_nonneg (α := ℝ) j)])
  have hW : AntitoneOn W (Set.Icc 1 ⌊Y⌋₊) := by
    intro i hi j hj hij
    have hi' : (0:ℝ) < i := Nat.cast_pos.mpr hi.1
    have hj' := hi'.trans_le (Nat.cast_le.mpr hij)
    exact pow_le_pow_left₀ (sub_nonneg.mpr (Real.log_le_log hj'
      ((Nat.cast_le.mpr hj.2).trans (Nat.floor_le hp.le))))
      (sub_le_sub_left (Real.log_le_log hi' (Nat.cast_le.mpr hij)) _) 2
  apply (prefix_weight hs (fun i _ => sq_nonneg _) hW).trans
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (log_square_initial hy)
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)

theorem log_cube_cost (hx : 1 ≤ X) :
    (Real.log X)^3 ≤ 216 * √X := by
  have hp := zero_le_one.trans hx
  have h₁ := Real.log_le_rpow_div hp (by norm_num : (0:ℝ) < 1/6)
  have h₂ : (X^((1:ℝ)/6))^3 = √X := by
    rw [← Real.rpow_mul_natCast hp,Real.sqrt_eq_rpow]
    norm_num
  have h := pow_le_pow_left₀ (Real.log_nonneg hx) h₁ 3
  linarith

theorem log_cube_increment (hy : 1 ≤ y) (hx : y ≤ X) :
    (Real.log X-Real.log y)^3 ≤ 432*√X*(√y-√(y-1)) := by
  have hy' := zero_lt_one.trans_le hy
  have hx' := hy'.trans_le hx
  have hh := log_cube_cost ((one_le_div hy').mpr hx)
  rw [Real.log_div hx'.ne' hy'.ne',Real.sqrt_div hx'.le] at hh
  refine hh.trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he : (√y-√(y-1))*(√y+√(y-1)) = 1 := by
    rw [mul_comm,← sq_sub_sq,Real.sq_sqrt hy'.le,Real.sq_sqrt (sub_nonneg.mpr hy)]
    ring
  have hm := Real.sqrt_le_sqrt (show y-1 ≤ y by linarith)
  have hl := mul_le_mul_of_nonneg_left (show √y+√(y-1) ≤ 2*√y by linarith)
    (sub_nonneg.mpr hm)
  rw [he] at hl
  linarith only [mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg X)]

theorem log_cube_initial (hx : 1 ≤ X) :
    ∑ p ∈ initial X, (Real.log X-Real.log p)^3 ≤ 432 * X := by
  have hp := zero_lt_one.trans_le hx
  let f (n : ℕ) := √((n:ℝ)-1)
  have h1 : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff hp.le).mpr (by simpa using hx)
  calc
    _ ≤ 432*√X*∑ n ∈ initial X, (f (n+1)-f n) := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      obtain ⟨hl,hu⟩ := (Unweighted.in_initial hp.le n).mp hn
      have hh := log_cube_increment (by exact_mod_cast hl : (1:ℝ) ≤ n) hu
      simpa only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using hh
    _ ≤ _ := by
      rw [initial,sum_Icc_sub h1 f]
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,sub_self,Real.sqrt_zero,sub_zero]
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hp.le))
        (by positivity : 0 ≤ 432*√X)).trans_eq (by
          rw [mul_assoc,← sq,Real.sq_sqrt hp.le])

/-- The diagonal cost of changing the logarithm is O(Z/log Y)
uniformly in the initial point, Y = x + Z. -/
theorem square_log_window (t : Endpoints.Window x Z) :
    Real.log (x+Z) * ∑ p ∈ localPrimes x Z, (Real.log (x+Z)-Real.log p)^2 ≤ 1376*Z := by
  have hz := zero_lt_one.trans t.lt
  rw [mul_sum]
  by_cases hx : x ≤ Z
  · have hs : localPrimes x Z ⊆ initial (x+Z) := (filter_subset _ _).trans t.subset
    let Δ := fun n : ℕ => Real.log (x+Z)-Real.log n
    calc
      _ = ∑ n ∈ localPrimes x Z, (Λ n*Δ n^2 + Δ n^3) := by
        refine sum_congr rfl fun n hn => ?_
        rw [vonMangoldt_apply_prime (mem_filter.mp hn).2]
        unfold Δ
        ring
      _ ≤ ∑ n ∈ initial (x+Z), (Λ n*Δ n^2 + Δ n^3) := by
        refine sum_le_sum_of_subset_of_nonneg hs (fun n hn _ => ?_)
        obtain ⟨hl,hu⟩ := within_initial _ n hn
        have h₀ : 0 ≤ Δ n := sub_nonneg.mpr (Real.log_le_log (by positivity) hu)
        exact add_nonneg (mul_nonneg vonMangoldt_nonneg (sq_nonneg _)) (by positivity)
      _ ≤ _ := by
        rw [sum_add_distrib]
        apply (add_le_add (log_square_mangoldt t.end_lt.le) (log_cube_initial t.end_lt.le)).trans
        linarith
  apply le_trans _ ((replace_log t).trans (show 80*Z ≤ 1376*Z by linarith))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hl,hu⟩ := (Pairs.mem_interval t.start hz.le).mp (mem_filter.mp hp).1
  have hp' := t.start.trans_lt hl
  have hn := Real.log_le_log hp' hu
  have hh := Real.log_le_log (zero_lt_one.trans t.end_lt) (show x+Z ≤ 2*p by linarith)
  rw [Real.log_mul (by norm_num) hp'.ne'] at hh
  exact mul_le_mul_of_nonneg_left ((sq _).le.trans
    (mul_le_of_le_one_left (sub_nonneg.mpr hn) (by linarith [Real.log_two_lt_d9]))) (Real.log_pos t.end_lt).le

end
end PrimeVariance.ConductorSieve
