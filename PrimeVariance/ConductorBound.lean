module

public import PrimeVariance.Layers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Nonprincipal conductors from a uniform prime estimate -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

variable {X B K M P₀ P : ℝ} {e u a s t r : ℕ} {I N : Finset ℕ}
  {b f : ℕ → ℂ} {W : ℤ → ℂ} {c : Sign} {T : Finset ℤ}

namespace Block

variable (h : Block X K P₀ P r e u a T W I b)
include h

theorem scalar_bound (ht : t ∈ partners (slice I e u) P s) (w : ℤ) :
    ‖scalar e u s t b w‖ ≤ K ^ 3 / (s * (e : ℝ) * t) := by
  have hi := ((mem_slice h.upos).mp (mem_filter.mp ht).2).2
  have ht' : Squarefree t := (h.support.sqfree _ hi).squarefree_of_dvd
    ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  have hk := h.bounds.pos
  exact (scalar_le h.bounds h.support h.Ple h.epos h.ele hi w).trans
    (mul_le_of_le_one_right (by positivity) (Translate.factor_norm_one ht' w))

theorem nonprincipal (hp : PrimeEstimate N X B) (hw : Window T M)
    (hF : Layers N T (joint c r f W) K) (hs : s ∈ initial P)
    (hm : s*a ≠ 1) (ht : t ∈ partners (slice I e u) P s) :
    ‖term r e u a T c N (mangoldtWeight f) W b s t‖ ≤
      6 * B * K ^ 4 * (Real.sqrt M + Real.sqrt P * M * (1/s)) * (1/t) := by
  obtain ⟨hs₀,hsP⟩ := within_initial _ _ hs
  have ht₀ := (within_initial P _ (mem_filter.mp ht).1).1
  have hk := h.bounds.pos
  have hb := hp.nonneg
  have hM := zero_lt_one.trans_le hw.one
  have he := h.epos
  have ha := h.apos
  have hP := (Nat.cast_nonneg _).trans hsP
  have hae : (a : ℝ) ≤ e := Nat.cast_le.mpr h.ale
  have hle : ((s*a : ℕ) : ℝ) ≤ X ^ 2 := by
    rw [sq,Nat.cast_mul]
    exact mul_le_mul (hsP.trans h.Ple) (hae.trans h.ele) (by positivity) h.bounds.Xpos.le
  have : NeZero (s*a) := ⟨(Nat.mul_pos hs₀ ha).ne'⟩
  apply (hp.term hm hle hw hF (by positivity) (fun k _ => h.scalar_bound ht (-(k*r)))).trans
  have hes : Real.sqrt a ≤ e := by
    apply (Real.sqrt_le_iff).mpr
    have he₁ : (1 : ℝ) ≤ e := by exact_mod_cast he
    exact ⟨by positivity,hae.trans (le_self_pow₀ he₁ (by decide : 2 ≠ 0))⟩
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  apply le_trans (b := B * (6 * (K * (K ^ 3 / (s * (e : ℝ) * t))) *
    (s * (e : ℝ) * Real.sqrt M + Real.sqrt P * e * M)))
  · gcongr
  · exact le_of_eq (by field_simp)

theorem remaining (hp : PrimeEstimate N X B) (hw : Window T M)
    (hF : Layers N T (joint c r f W) K) (hP : 0 ≤ P) :
    ‖∑ s ∈ initial P with s*a ≠ 1, ∑ t ∈ partners (slice I e u) P s,
      term r e u a T c N (mangoldtWeight f) W b s t‖ ≤
      6 * B * K ^ 6 * (P * Real.sqrt M + Real.sqrt P * M) := by
  let S := (initial P).filter fun s => s*a ≠ 1
  have hK := h.bounds.pos
  have hB := hp.nonneg
  have hM := zero_lt_one.trans_le hw.one
  have hS : Within S P := fun s hs => within_initial _ _ (mem_filter.mp hs).1
  have hc : (S.card : ℝ) ≤ P*K :=
    (card_within hS hP).trans (le_mul_of_one_le_right hP h.bounds.one)
  have hh := h.bounds.harmonic S (fun s hs => ⟨(hS _ hs).1, (hS _ hs).2.trans h.Ple⟩)
  calc
    _ ≤ ∑ s ∈ S, 6 * B * K ^ 4 * (Real.sqrt M + Real.sqrt P * M * (1/s)) * K := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
      have ht : Within (partners (slice I e u) P s) X := by
        intro t ht
        obtain ⟨ht₀,ht₁⟩ := within_initial _ _ (mem_filter.mp ht).1
        exact ⟨ht₀,ht₁.trans h.Ple⟩
      apply le_trans _ (mul_le_mul_of_nonneg_left (h.bounds.harmonic _ ht) (by positivity))
      rw [mul_sum]
      exact (norm_sum_le _ _).trans (sum_le_sum fun _ ht => h.nonprincipal hp hw hF
        (mem_filter.mp hs).1 (mem_filter.mp hs).2 ht)
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      apply le_trans (b := 6 * B * K ^ 4 *
        (P*K * Real.sqrt M + Real.sqrt P * M * K) * K)
      · gcongr
      · exact le_of_eq (by ring)

theorem combined (hp : PrimeEstimate N X B) (hw : Window T M)
    (hF : Layers N T (joint c r f W) K) (hP : 0 ≤ P)
    {L : ℝ} (hL : (∑ n ∈ N, ‖mangoldtWeight f n‖) ≤ L) :
    ‖∑ s ∈ initial P, ∑ t ∈ partners (slice I e u) P s,
      term r e u a T c N (mangoldtWeight f) W b s t‖ ≤
      L * M * (K ^ 7 / P₀) + 6 * B * K ^ 6 * (P * Real.sqrt M + Real.sqrt P * M) := by
  have hK := h.bounds.pos
  have hP₀ := h.Ppos
  have hL₀ := (sum_nonneg (fun _ _ => norm_nonneg _)).trans hL
  have hM := zero_lt_one.trans_le hw.one
  rw [← sum_filter_add_sum_filter_not (s := initial P) (fun s => s*a = 1)]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h.remaining hp hw hF hP))
  by_cases hh : ∃ s ∈ initial P, s*a = 1
  · obtain ⟨s,hs,hh⟩ := hh
    have hs₁ := Nat.eq_one_of_dvd_one (show s ∣ 1 from hh ▸ dvd_mul_right s a)
    subst s
    rw [one_mul] at hh
    subst a
    have he : (initial P).filter (fun s => s*1 = 1) = {1} := by
      ext i
      simp only [mem_filter,mul_one,mem_singleton,and_iff_right_iff_imp]
      exact fun he => he.symm ▸ hs
    rw [he,sum_singleton]
    apply (h.principal rfl c N _).trans
    gcongr
    exact hw.card
  · rw [filter_eq_empty_iff.mpr (fun s hs hsa => hh ⟨s,hs,hsa⟩), sum_empty, norm_zero]
    positivity
end Block


theorem conductor_total (h : Bounds X K) (hI : Support I b P₀ P K) (h₀ : 0 < P₀)
    (hP : 0 ≤ P) (hPX : P ≤ X) (he : 0 < e) (heX : (e : ℝ) ≤ X)
    (hr : ShiftRange X r T) (hW : ∀ m, ‖W m‖ ≤ K)
    (hp : PrimeEstimate N X B) (hw : Window T M)
    (hF : Layers N T (joint c r f W) K)
    {L : ℝ} (hL : (∑ n ∈ N, ‖mangoldtWeight f n‖) ≤ L) :
    ‖expandCells r e T c N (mangoldtWeight f) W I b‖ ≤
      K ^ 2 * (L * M * (K ^ 7 / P₀) +
        6 * B * K ^ 6 * (P * Real.sqrt M + Real.sqrt P * M)) := by
  have hK := h.pos
  have hB := hp.nonneg
  have hM := zero_lt_one.trans_le hw.one
  have hL₀ := (sum_nonneg (fun _ _ => norm_nonneg _)).trans hL
  have heu := h.small he heX
  have hloc : ((locals e).card : ℝ) ≤ K :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans heu
  have : NeZero e := ⟨he.ne'⟩
  rw [expanded r T c N _ W hI]
  let R := L * M * (K ^ 7 / P₀) + 6 * B * K ^ 6 * (P * Real.sqrt M + Real.sqrt P * M)
  apply le_trans (b := ∑ _u ∈ locals e, ∑ _a ∈ e.divisors, R)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun u hu =>
      (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_))
    have hb : Block X K P₀ P r e u a T W I b := ⟨h,hI,h₀,hPX,heX,hu,ha,hr,hW⟩
    exact hb.combined hp hw hF hP hL
  · rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hloc heu (by positivity) hK.le) (by positivity)

/-- Both terms of the one-modulus sieve fit the same scale when M ≤ P. -/
theorem squeeze_sieve {d : ℝ} (hd : 1 ≤ d) (hM : 0 ≤ M) (hMP : M ≤ P) :
    P * Real.sqrt (d*M) + Real.sqrt P * (d*M) ≤ 2*d*P*Real.sqrt M := by
  have hd' := zero_le_one.trans hd
  have hP := hM.trans hMP
  have hx : Real.sqrt d ≤ d := (Real.sqrt_le_iff).mpr
    ⟨hd',le_self_pow₀ hd (by decide : 2 ≠ 0)⟩
  rw [Real.sqrt_mul hd']
  have hh : Real.sqrt P * M ≤ P * Real.sqrt M := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hP, Real.sq_sqrt hM]
    nlinarith [mul_le_mul_of_nonneg_left hMP (mul_nonneg hP hM)]
  refine (add_le_add (show P * (Real.sqrt d * Real.sqrt M) ≤ P * (d * Real.sqrt M)
    by gcongr) (show Real.sqrt P * (d*M) ≤ d * (P * Real.sqrt M) by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hh hd')).trans_eq (by ring)
end Mixed

end
end PrimeVariance
