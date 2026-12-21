module

public import PrimeVariance.Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restoring the excluded prime powers in the expanded sum -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

variable {X K P₀ P : ℝ} {e l q r : ℕ} {I s : Finset ℕ} {b A : ℕ → ℂ}
  {W : ℤ → ℂ} {c : Sign} {T : Finset ℤ}

theorem cell_error (h : Bounds X K) (hq : 0 < q) (hqX : (q : ℝ) ≤ X)
    (he : 0 < e) (heq : e ∣ q) (hl : Squarefree l) (hlX : (l : ℝ) ≤ X)
    (hs : Within s X) (hA : ∀ n ∈ s, ‖A n‖ ≤ Λ n * K) (hW : ∀ m, ‖W m‖ ≤ K)
    (r : ℕ) (T : Finset ℤ) (c : Sign) :
    ‖cells r T c (unitsIn q s) A W (direct e l) - cells r T c s A W (extended e l)‖ ≤
      l * K ^ 7 * T.card := by
  have hK := h.pos
  have hl₀ := Nat.pos_of_ne_zero hl.ne_zero
  have ht := Nat.mul_pos hq hl₀
  have heX := (Nat.cast_le.mpr (Nat.le_of_dvd hq heq)).trans hqX
  have hc : ((q*l : ℕ) : ℝ) ≤ X ^ 2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul hqX hlX (by positivity) h.Xpos.le
  let row (n : ℕ) (f : ℤ → ℤ → ℂ) :=
    A n * ∑ k ∈ T, W (orient c n + k*r) * f (orient c n) (-(k*r))
  have hr (n : ℕ) (hn : n ∈ s) (f : ℤ → ℤ → ℂ)
      (hf : ∀ x w, ‖f x w‖ ≤ l * K ^ 3) : ‖row n f‖ ≤ Λ n * l * K ^ 5 * T.card := by
    have hn' := vonMangoldt_nonneg (n := n)
    unfold row
    rw [norm_mul]
    calc
      _ ≤ Λ n * K * ∑ _k ∈ T, K * (l * K ^ 3) := by
        apply mul_le_mul (hA _ hn) _ (norm_nonneg _) (by positivity)
        refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (hW _) (hf _ _) (norm_nonneg _) hK.le
      _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
  unfold cells unitsIn
  rw [sum_filter]
  apply le_trans _ (show Real.log X / Real.log 2 * Real.log (↑(q*l) : ℝ) *
    (l * K ^ 6 * T.card) ≤ l * K ^ 7 * T.card from
    (mul_le_mul_of_nonneg_right (h.excluded ht hc)
      (by positivity : 0 ≤ l * K ^ 6 * T.card)).trans_eq (by ring))
  refine excluded_error h.scale (fun n hn => (hs _ hn).2) ht (by positivity) ?_ ?_
  · intro n _ hn
    rw [ite_eq_left ((Nat.coprime_mul_iff_right.mp hn).1)]
    simp_rw [extended_eq hl he heq hn c]
  · intro n hn _
    apply (norm_sub_le _ _).trans
    have he' := hr n hn _ (extended_le h he heX hl hlX)
    have hd' := hr n hn (direct e l) (fun x w => (direct_le hl _ _ _).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.one)))
    have hn' := vonMangoldt_nonneg (n := n)
    have hh : Λ n * l * K ^ 5 * T.card + Λ n * l * K ^ 5 * T.card ≤
        Λ n * (l * K ^ 6 * T.card) := by
      rw [← two_mul, show Λ n * (l * K ^ 6 * T.card) =
        K * (Λ n * l * K ^ 5 * T.card) by ring]
      exact mul_le_mul_of_nonneg_right h.two (by positivity)
    apply le_trans _ hh
    refine add_le_add ?_ he'
    split
    · exact hd'
    · rw [norm_zero]; positivity

/-- The factor 1/l in the coefficient cancels the entire size l of the expanded kernel. -/
theorem shifts_error (h : Bounds X K) (hq : 0 < q) (hqX : (q : ℝ) ≤ X)
    (he : 0 < e) (heq : e ∣ q) (hI : Support I b P₀ P K) (hP : 0 ≤ P) (hPX : P ≤ X)
    (hs : Within s X) (hA : ∀ n ∈ s, ‖A n‖ ≤ Λ n * K) (hW : ∀ m, ‖W m‖ ≤ K)
    (r : ℕ) (T : Finset ℤ) (c : Sign) :
    ‖shifts r e T c (unitsIn q s) A (fun m => W m * testWeight I b m) -
      expandCells r e T c s A W I b‖ ≤ P * K ^ 8 * T.card := by
  have hK := h.pos
  rw [direct_eq, expandCells, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _l ∈ I, K ^ 8 * T.card := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun l hl => ?_)
      have hl' := (hI.within l hl).1
      rw [← mul_sub, norm_mul]
      exact (mul_le_mul (hI.coeff l hl) (cell_error h hq hqX he heq (hI.sqfree l hl)
        ((hI.upper l hl).trans hPX) hs hA hW r T c) (norm_nonneg _) (by positivity)).trans_eq
          (by field_simp)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_assoc P]
      exact mul_le_mul_of_nonneg_right (card_within hI.within hP) (by positivity)

theorem signal_bounds (h : Bounds X K) (hq : 0 < q) (hqX : (q : ℝ) ≤ X)
    (hI : Support I b P₀ P K) (hPX : P ≤ X) (hs : Within s X)
    (hA : ∀ n ∈ s, ‖A n‖ ≤ Λ n * K) (hW : ∀ m, ‖W m‖ ≤ K) :
    let B := fun m => W m * testWeight I b m
    ‖signal (unitsIn q s) A B‖ ≤ X * K ^ 6 ∧
    ‖signal (unitsIn q s) A B - signal s A B‖ ≤ K ^ 6 := by
  intro B
  have hK := h.pos
  have hX₂ := le_self_pow₀ h.scale (by decide : 2 ≠ 0)
  have hc (n : ℕ) (hn : n ∈ s) : ‖A n * B n‖ ≤ Λ n * K ^ 5 := by
    obtain ⟨hn₀,hnX⟩ := hs n hn
    have hl := vonMangoldt_nonneg (n := n)
    have h' := weight_le h hI hPX (m := n) (by positivity) (by
      rw [Int.natAbs_natCast]; exact hnX.trans hX₂)
    unfold B
    rw [norm_mul, norm_mul]
    exact (mul_le_mul (hA n hn) (mul_le_mul (hW _) h' (norm_nonneg _) hK.le)
      (by positivity) (by positivity)).trans_eq (by ring)
  constructor
  · have hu : Within (unitsIn q s) X := fun n hn => hs n (mem_filter.mp hn).1
    calc
      _ ≤ ∑ _n ∈ unitsIn q s, K ^ 6 := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
        obtain ⟨hp,hx⟩ := hu n hn
        apply (hc n (mem_filter.mp hn).1).trans
        rw [pow_succ' K 5]
        exact mul_le_mul_of_nonneg_right (h.vonMangoldt_le hp hx) (by positivity)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_within hu h.Xpos.le) (by positivity)
  · rw [signal, signal, unitsIn, sum_filter]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (h.excluded hq (hqX.trans hX₂))
      (by positivity : 0 ≤ K ^ 5)).trans_eq (pow_succ' K 5).symm)
    refine excluded_error h.scale (fun n hn => (hs _ hn).2) hq (by positivity) ?_ ?_
    · exact fun _ _ hn => ite_eq_left hn
    · intro n hn hnc
      rw [ite_eq_right hnc, zero_sub, norm_neg]
      exact hc _ hn

/-- A finite form of the reduction to the expanded nonzero shifts.
Here M bounds the length divided by q/r. -/
theorem reduction [NeZero q] (σ : Sign)
    (h : Bounds X K) (hqX : (q : ℝ) ≤ X)
    (hI : Support I b P₀ P K) (hP : 0 ≤ P) (hPX : P ≤ X)
    (hs : Within s X) (hA : ∀ n ∈ s, ‖A n‖ ≤ Λ n * K) (hW : ∀ m, ‖W m‖ ≤ K)
    (hfin : FiniteWeight W) (hneg : ∀ n ∈ s, W (-(n : ℤ)) = 0)
    (U : Sign → ℕ → Finset ℤ) (h₀ : ∀ c r, r ∈ q.divisors → 0 ∉ U c r)
    (hcover : ∀ c n, n ∈ s → ∀ r ∈ q.divisors, Covers (U c r) (orient c n) r W)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hsize : ∀ c r, r ∈ q.divisors → ((U c r).card : ℝ) ≤ (↑(q/r) : ℝ) * M)
    (hbound : ∀ c r, r ∈ q.divisors → ∀ e ∈ (q/r).divisors,
      ‖expandCells r e (U c r) c s A W I b‖ ≤ (↑(q/r) : ℝ) * R) :
    let B := fun m => W m * testWeight I b m
    ‖paired q σ s A B - (family q σ).card * signal s A B‖ ≤
      q * K ^ 2 * (P * K ^ 8 * M + R) + 2 * X * K ^ 6 := by
  intro B
  have hK := h.pos
  have hq := NeZero.pos q
  have hb : FiniteWeight B := by
    obtain ⟨t,ht⟩ := hfin
    exact ⟨t,fun m hm => by simp [B,ht m hm]⟩
  have hcov (c : Sign) (n : ℕ) (hn : n ∈ s) (r : ℕ) (hr : r ∈ q.divisors) :
      Covers (U c r) (orient c n) r B :=
    fun k hk hk' => hcover c n hn r hr k hk (left_ne_zero_of_mul hk')
  have ho (c : Sign) :
      ‖oriented q c s A B - (primitive q).card * along c (unitsIn q s) A B‖ ≤
        q * K ^ 2 * (P * K ^ 8 * M + R) := by
    refine le_trans (shifts_bound hb (h₀ c) (hcov c)
      (by positivity : 0 ≤ P * K ^ 8 * M + R) ?_) ?_
    · intro r hr e he
      have heq := (Nat.dvd_of_mem_divisors he).trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hr))
      have ht := shifts_error h hq hqX (Nat.pos_of_mem_divisors he) heq hI hP hPX
        hs hA hW r (U c r) c
      rw [mul_add]
      apply (norm_le_norm_sub_add _ (expandCells r e (U c r) c s A W I b)).trans
      refine add_le_add (ht.trans ?_) (hbound c r hr e he)
      exact (mul_le_mul_of_nonneg_left (hsize c r hr) (by positivity :
        0 ≤ P * K ^ 8)).trans_eq (by ring)
    · have hqK := h.small hq hqX
      gcongr
  apply (projection_error σ s A B hb (fun n hn => by simp [B,hneg n hn]) ho).trans
  obtain ⟨h₁,h₂⟩ := signal_bounds h hq hqX hI hPX hs hA hW
  rw [add_assoc]
  apply add_le_add_right
  exact (add_le_add h₁ (mul_le_mul hqX h₂ (norm_nonneg _) h.Xpos.le)).trans_eq (by ring)

end Mixed

end
end PrimeVariance
