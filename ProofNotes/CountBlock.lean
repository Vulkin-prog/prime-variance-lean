module

public import ProofNotes.CountFractional
public import PrimeVariance.FirstMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The prime counts and the logarithmic weights on the same characters

The cost of replacing log p by log X has second moment O(Q² X). A
summation over all positive integers suffices in this estimate. -/

open Finset Filter ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Mixed Vaughan

variable {X δ : ℝ}

open Fractional
variable {Q C y : ℝ}

theorem log_cost (hx : 1 ≤ X) :
    (Real.log X)^2 ≤ 16 * √X := by
  have hp := zero_le_one.trans hx
  have h₁ := Real.log_le_rpow_div hp (by norm_num : (0:ℝ) < 1/4)
  have h₂ : (X^((1:ℝ)/4))^2 = √X := by
    rw [← Real.rpow_mul_natCast hp,Real.sqrt_eq_rpow]
    norm_num
  have h := pow_le_pow_left₀ (Real.log_nonneg hx) h₁ 2
  linarith

theorem log_increment (hy : 1 ≤ y) (hx : y ≤ X) :
    (Real.log X-Real.log y)^2 ≤ 32*√X*(√y-√(y-1)) := by
  have hy' := zero_lt_one.trans_le hy
  have hx' := hy'.trans_le hx
  have hh := log_cost ((one_le_div hy').mpr hx)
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

theorem log_square_total (hx : 1 ≤ X) :
    ∑ p ∈ primes X, (Real.log X-Real.log p)^2 ≤ 32 * X := by
  have hp := zero_lt_one.trans_le hx
  let f (n : ℕ) := √((n:ℝ)-1)
  have h1 : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff hp.le).mpr (by simpa using hx)
  calc
    _ ≤ ∑ n ∈ initial X, (Real.log X-Real.log n)^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ 32*√X*∑ n ∈ initial X, (f (n+1)-f n) := by
      rw [mul_sum]
      apply sum_le_sum
      intro n hn
      obtain ⟨hl,hu⟩ := (in_initial hp.le n).mp hn
      have hh := log_increment (by exact_mod_cast hl : (1:ℝ) ≤ n) hu
      simpa only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right] using hh
    _ ≤ _ := by
      rw [initial,sum_Icc_sub h1 f]
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,sub_self,Real.sqrt_zero,sub_zero]
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hp.le))
        (by positivity : 0 ≤ 32*√X)).trans_eq (by
          rw [mul_assoc,← sq,Real.sq_sqrt hp.le])

def discrepancy (X : ℝ) (i : Point) : ℝ :=
  ‖(Real.log X:ℂ) * (∑ p ∈ primes X, i.2 p) - twist (primes X) logWeight i.2‖

theorem discrepancy_second (hx : 1 ≤ X) (hQ : 0 ≤ Q) (hX : X ≤ Q^2) (σ : Sign) :
    ∑ i ∈ points Q σ, discrepancy X i ^ 2 ≤ 1408*Q^2*X := by
  let z (p : ℕ) : ℂ := ↑(Real.log X-Real.log p)
  have he (i : Point) : discrepancy X i = ‖∑ p ∈ primes X, z p * i.2 p‖ := by
    simp only [discrepancy,twist,logWeight,z,Complex.ofReal_sub,mul_sum,sub_mul,sum_sub_distrib]
  have hw : Within (primes X) X := fun n hn => within_initial _ n ((mem_filter.mp hn).1)
  have hz : ∑ p ∈ primes X, ‖z p‖^2 ≤ 32*X := by
    simpa only [z,Complex.norm_real,Real.norm_eq_abs,sq_abs] using log_square_total hx
  simp only [he]
  refine (block_sieve hQ σ hx hw z).trans ?_
  refine (mul_le_mul (by linarith : 28*X+16*Q^2 ≤ 44*Q^2) hz
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem discrepancy_first (hx : 1 ≤ X) (hQ : 0 < Q) (hX : X ≤ Q^2) (σ : Sign) :
    ∑ i ∈ points Q σ, discrepancy X i ≤ 2*√1408*Q^2*√X := by
  have hp := zero_lt_one.trans_le hx
  refine cauchy_upper (by positivity) (by positivity) (by norm_num)
    ((points_size Q σ).le.trans (size_upper hQ.le σ)) ?_
  rw [Real.sq_sqrt hp.le]
  exact discrepancy_second hx hQ.le hX σ

/-- Least magnitude with each of the three sums scaled to the same units. -/
def least (X : ℝ) (i : Point) : ℝ :=
  min ‖A X i.2‖ (min ‖twist (primes X) logWeight i.2‖
    (Real.log X * ‖∑ p ∈ primes X, i.2 p‖))

/-- The largest of the same three magnitudes. -/
def greatest (X : ℝ) (i : Point) : ℝ :=
  max ‖A X i.2‖ (max ‖twist (primes X) logWeight i.2‖
    (Real.log X * ‖∑ p ∈ primes X, i.2 p‖))

theorem least_le (hx : 1 < X) (i : Point) :
    0 ≤ least X i ∧ least X i ≤ value Exc.unitCut X i ∧
    value Exc.unitCut X i ≤ greatest X i := by
  rw [value,Exc.unitCut_prime (zero_lt_one.trans hx)]
  refine ⟨le_min (norm_nonneg _) (le_min (norm_nonneg _) ?_),min_le_left _ _,le_max_left _ _⟩
  exact mul_nonneg (Real.log_nonneg hx.le) (norm_nonneg _)

theorem spread_bounds (hx : 1 < X) (i : Point) (hC : 0 ≤ C)
    (h : ‖A X i.2 - twist (primes X) logWeight i.2‖ ≤ C) :
    greatest X i - least X i ≤ 2*C+2*discrepancy X i := by
  have ha := abs_le.mp ((abs_norm_sub_norm_le _ _).trans h)
  have ht := abs_norm_sub_norm_le ((Real.log X:ℂ) * (∑ p ∈ primes X, i.2 p))
    (twist (primes X) logWeight i.2)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hx.le)] at ht
  change _ ≤ discrepancy X i at ht
  have hb := abs_le.mp ht
  have hd : 0 ≤ discrepancy X i := norm_nonneg _
  let Y := ‖A X i.2‖
  have h₁ : greatest X i ≤ Y + C + discrepancy X i := by
    refine max_le ?_ (max_le ?_ ?_) <;> unfold Y <;> linarith
  have h₂ : Y - C - discrepancy X i ≤ least X i := by
    refine le_min ?_ (le_min ?_ ?_) <;> unfold Y <;> linarith
  linarith

theorem spread_first :
    ∃ B : ℝ, 0 < B ∧ ∀ {X Q : ℝ}, 1 < X → 0 < Q → X ≤ Q^2 → ∀ σ : Sign,
      (∑ i ∈ points Q σ, greatest X i) - (∑ i ∈ points Q σ, least X i) ≤ B*Q^2*√X := by
  obtain ⟨C,hC,hb⟩ := uniform_errors
  refine ⟨8*C+4*√1408,by positivity,?_⟩
  intro X Q hx hQ hX σ
  have hp := zero_lt_one.trans hx
  rw [← sum_sub_distrib]
  refine (sum_le_sum (s := points Q σ) (fun i _ =>
    spread_bounds hx i (by positivity) (hb hx i.2).1)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,points_size]
  have hi := mul_le_mul_of_nonneg_right (size_upper hQ.le σ)
    (show 0 ≤ 2*(C*√X) by positivity)
  linarith only [hi,discrepancy_first hx.le hQ hX σ]

/-- Corollary 12.2 with a common family of large values. -/
theorem first_joint (hd : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ X : ℝ in atTop, ∀ {Q : ℝ}, X^((2:ℝ)/3+δ) ≤ Q → Q ≤ X/2 → ∀ σ : Sign,
        let L := √(X * Real.log X)
        let S := points Q σ
        c * L ≤ (∑ i ∈ S, least X i)/Q^2 ∧
        (∑ i ∈ S, greatest X i)/Q^2 ≤ C * L ∧
        c * Q^2 ≤ ((S.filter fun i => c * L ≤ least X i).card:ℝ) := by
  obtain ⟨B,hB,hb⟩ := spread_first
  obtain ⟨a,A,ha,hA,ht⟩ := firstMoment (Fractional.lower (k := 2) le_rfl Exc.unitCut_bv)
    Exc.unitCut_bv (by rw [Exc.unitCut_energy]; norm_num) δ hd
  let D := cost Exc.unitCut
  have hD : 0 < D := cost_pos _
  let c := min (a/2/8) ((a/2)^2/(4*D))
  have hc : 0 < c := by unfold c; positivity
  have hc₁ : c ≤ a/2/8 := min_le_left _ _
  have hc₂ : c ≤ (a/2)^2/(4*D) := min_le_right _ _
  refine ⟨c,A+a/2,hc,by positivity,?_⟩
  filter_upwards [ht,absorb_error B ha,eventually_ge_atTop (2:ℝ)] with X he hu hx Q hQ hQ' σ
  have hx' : 1 < X := by linarith
  have hp := zero_lt_one.trans hx'
  have hl := Real.log_pos hx'
  have hq := (show 0 < X^((2:ℝ)/3+δ) by positivity).trans_le hQ
  have hm : 0 < Q^2 := by positivity
  have hX := squared_block hx'.le hd hQ
  let N := √(X*Real.log X)
  let S := points Q σ
  have hn : 0 < N := by unfold N; positivity
  have hs : (S.card:ℝ) ≤ 4*Q^2 := (points_size Q σ).le.trans (size_upper hq.le σ)
  obtain ⟨h₁,h₂,_⟩ := he hQ hQ' σ
  have eq : (∑ q ∈ interval Q Q, ∑ χ ∈ family q σ, ‖primeSum Exc.unitCut 0 X 2 χ‖) =
      ∑ i ∈ S, value Exc.unitCut X i := by
    rw [show S = (interval Q Q).sigma (family · σ) by rfl,sum_sigma]
    rfl
  rw [eq,le_div_iff₀ hm] at h₁
  rw [eq,div_le_iff₀ hm] at h₂
  have e : (∑ i ∈ S, greatest X i) - (∑ i ∈ S, least X i) ≤ a/2*Q^2*N :=
    (hb hx' hq hX σ).trans (by
      unfold N
      linarith only [mul_le_mul_of_nonneg_right hu hm.le])
  have lo : a/2*Q^2*N ≤ ∑ i ∈ S, least X i := by
    have hh := sum_le_sum (s := S) fun i _ => (least_le hx' i).2.2
    unfold N at e ⊢
    linarith only [h₁,e,hh]
  have hi : ∑ i ∈ S, least X i^2 ≤ D*Q^2*N^2 := by
    unfold N
    rw [Real.sq_sqrt (by positivity)]
    exact (sum_le_sum (fun i _ =>
      pow_le_pow_left₀ (least_le hx' i).1 (least_le hx' i).2.1 2)).trans
        (value_second Exc.unitCut_bv hx hq.le hX σ)
  dsimp only
  rw [le_div_iff₀ hm,div_le_iff₀ hm]
  refine ⟨?_,?_,(mul_le_mul_of_nonneg_right hc₂ hm.le).trans
    (large_values hm hn hD hs (half_pos ha) hc hc₁ lo hi)⟩
  · rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : c ≤ a/2) hm.le) hn.le).trans lo
  · have hh := sum_le_sum (s := S) fun i _ => (least_le hx' i).2.1
    unfold N at e
    linarith only [h₂,e,hh]

/-- Even the phases agree up to a relative error of order (log X)^(-1/2)
on a positive proportion of the characters in every block. -/
theorem joint_approximation (hd : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ X : ℝ in atTop, ∀ {Q : ℝ}, X^((2:ℝ)/3+δ) ≤ Q → Q ≤ X/2 → ∀ σ : Sign,
        c * Q^2 ≤ (((points Q σ).filter fun i =>
          c*√(X*Real.log X) ≤ least X i ∧
          ‖A X i.2 - twist (primes X) logWeight i.2‖ ≤ C*√X ∧
          discrepancy X i ≤ C*√X).card:ℝ) := by
  obtain ⟨a,B,ha,_,ht⟩ := first_joint hd
  obtain ⟨E,hE,hb⟩ := uniform_errors
  let D := 2*√1408
  let C := max E (D/(a/2))
  have hC : 0 < C := hE.trans_le (le_max_left _ _)
  have hc : D ≤ a/2*C := by
    rw [mul_comm]
    exact (div_le_iff₀ (half_pos ha)).mp (le_max_right _ _)
  refine ⟨a/2,C,half_pos ha,hC,?_⟩
  filter_upwards [ht,eventually_gt_atTop (1:ℝ)] with X hu hx Q hQ hQ' σ
  have hp := zero_lt_one.trans hx
  have hq := (show 0 < X^((2:ℝ)/3+δ) by positivity).trans_le hQ
  let S := points Q σ
  let T := S.filter fun i => a*√(X*Real.log X) ≤ least X i
  let F (i : Point) := discrepancy X i ≤ C*√X
  have hlarge : a*Q^2 ≤ (T.card : ℝ) := (hu hQ hQ' σ).2.2
  have hsmall : ((T.filter fun i => ¬ F i).card:ℝ) ≤ a/2*Q^2 := by
    rw [← mul_le_mul_iff_left₀ (show 0 < C*√X by positivity),← nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum (g := discrepancy X) (fun i hi =>
      (lt_of_not_ge (mem_filter.mp hi).2).le)) ?_
    refine le_trans (sum_le_sum_of_subset_of_nonneg
      (Subset.trans (filter_subset _ _) (filter_subset _ _)) (fun _ _ _ => norm_nonneg _)) ?_
    refine (discrepancy_first hx.le hq (squared_block hx.le hd hQ) σ).trans ?_
    change D*Q^2*√X ≤ _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg Q))
      (Real.sqrt_nonneg X)).trans_eq (by ring)
  have hcount := congrArg (Nat.cast : ℕ → ℝ) (card_filter_add_card_filter_not (s := T) F)
  rw [Nat.cast_add] at hcount
  have ht' : a/2*Q^2 ≤ ((T.filter F).card:ℝ) := by linarith
  refine ht'.trans (Nat.cast_le.mpr (card_le_card ?_))
  intro i hi
  obtain ⟨hm,hf⟩ := mem_filter.mp hi
  obtain ⟨hs,hg⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hs,(mul_le_mul_of_nonneg_right (half_le_self ha.le)
      (Real.sqrt_nonneg _)).trans hg,
    (hb hx i.2).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)),hf⟩

end
end PrimeVariance.Unweighted
