module

public import PrimeVariance.SquareMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing complete periods in the short character sum -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

namespace Exc

variable {q d i j : ℕ} [NeZero q] {H : ℝ}

theorem one_period {χ : DC q} (hχ : χ ≠ 1) :
    ∑ i ∈ range q, conj (χ ((i:ZMod q)+1)) = 0 := by
  have he : ∑ i ∈ range q, χ ((i:ZMod q)+1) = ∑ x, χ (x+1) := by
    refine sum_nbij' (fun n => (n:ZMod q)) ZMod.val (fun _ _ => mem_univ _)
      (fun x _ => mem_range.mpr (ZMod.val_lt x)) (fun _ h => ZMod.val_natCast_of_lt
        (mem_range.mp h)) (fun _ _ => ZMod.natCast_zmod_val _) (fun _ _ => rfl)
  rw [← map_sum,he,show (∑ x, χ (x+1)) = ∑ x, χ x from (Equiv.addRight (1 : ZMod q)).bijective.sum_comp χ,
    MulChar.sum_eq_zero_of_ne_one hχ,_root_.map_zero]

theorem remove_periods {χ : DC q} (hχ : χ ≠ 1) (j : ℕ) :
    ∑ k ∈ Icc 1 j, conj (χ k) = ∑ k ∈ Icc 1 (j%q), conj (χ k) := by
  have he (n : ℕ) : ∑ k ∈ Icc 1 n, conj (χ k) = ∑ i ∈ range n, conj (χ ((i:ZMod q)+1)) := by
    rw [show Icc 1 n = Ico 1 (n+1) by ext; simp, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [Nat.cast_add,Nat.cast_one,add_comm (1 : ZMod q)]
  rw [he,he]
  have hr (m : ℕ) : ∑ i ∈ range (m*q+j%q), conj (χ ((i:ZMod q)+1)) =
      ∑ i ∈ range (j%q), conj (χ ((i:ZMod q)+1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,add_comm (m*q),add_assoc,sum_range_add,one_period hχ,zero_add]
      simpa only [Nat.cast_add,ZMod.natCast_self,zero_add] using ih
  simpa only [Nat.div_add_mod' j q] using hr (j/q)

theorem primitive_ne_one {χ : DC q} (hq : q ≠ 1) (hχ : χ ∈ primitive q) : χ ≠ 1 := by
  rintro rfl
  exact hq (((mem_primitive _).mp hχ).symm.trans DirichletCharacter.conductor_one)

theorem primitive_prefix (hq : q ≠ 1) (hH : 1 ≤ H) (hj : (j:ℝ) ≤ H) :
    ∑ χ ∈ primitive q, ‖∑ k ∈ Icc 1 j, conj (χ k)‖^2 ≤ 32*q*H := by
  let L := min (q:ℝ) H
  let T := (Icc 1 (j%q)).image (fun n : ℕ => (n:ℤ))
  have hm := Nat.mod_lt j (NeZero.pos q)
  have hc : ((j%q:ℕ):ℝ) ≤ L := le_min (Nat.cast_le.mpr hm.le)
    ((Nat.cast_le.mpr (Nat.mod_le _ _)).trans hj)
  have hw : Window T L := by
    refine ⟨le_min (by exact_mod_cast NeZero.pos q) hH,?_,0,?_⟩
    · unfold T; rw [card_image_of_injective _ Nat.cast_injective,
        Nat.card_Icc,Nat.add_sub_cancel]
      exact hc
    · intro k hk
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
      rw [Int.cast_zero,zero_add,Int.cast_natCast]
      exact ⟨by positivity,(Nat.cast_le.mpr (mem_Icc.mp hn).2).trans hc⟩
  apply le_trans _ (show (28*L+4*q)*(L*1^2) ≤ 32*q*H by
    have hu : L ≤ q := min_le_left _ _
    have hv : L ≤ H := min_le_right _ _
    have h₀ := hw.one
    simpa only [one_pow,mul_one] using
      mul_le_mul (show 28*L+4*q ≤ 32*q by linarith) hv (by linarith) (by positivity))
  apply le_trans _ (hw.mean_sq q (z := fun _ => 1) (fun _ _ => by simp))
  refine sum_le_sum fun χ hχ => ?_
  rw [remove_periods (primitive_ne_one hq hχ)]
  unfold T
  rw [sum_image Nat.cast_injective.injOn]
  simp


omit [NeZero q] in
theorem multiples (hd : 0 < d) (χ : DC q) (j : ℕ) :
    (∑ k ∈ Icc 1 j with d ∣ k, conj (χ k)) = conj (χ d) * ∑ k ∈ Icc 1 (j/d), conj (χ k) := by
  rw [mul_sum]
  symm
  refine sum_nbij' (fun k => k*d) (fun n => n/d) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hl hd,(Nat.le_div_iff_mul_le hd).mp hu⟩,
      dvd_mul_left _ _⟩
  · intro n hn
    obtain ⟨h,h'⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by
      rw [one_mul]; exact Nat.le_of_dvd hl h'),Nat.div_le_div_right hu⟩
  · exact fun k _ => Nat.mul_div_cancel _ hd
  · exact fun n hn => Nat.div_mul_cancel (mem_filter.mp hn).2
  · intro k _
    rw [Nat.cast_mul,map_mul χ,map_mul,mul_comm]

theorem primitive_multiples (hq : q ≠ 1) (hH : 1 ≤ H) (hj : (j:ℝ) ≤ H) (hd : 0 < d) :
    ∑ χ ∈ primitive q, ‖∑ k ∈ Icc 1 j with d ∣ k, conj (χ k)‖^2 ≤ 32*q*H := by
  apply le_trans _ (primitive_prefix hq hH ((Nat.cast_le.mpr (Nat.div_le_self j d)).trans hj))
  refine sum_le_sum fun χ _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [multiples hd, norm_mul, Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

variable {h m k : ℕ} {K : ℝ}

/-- Select a gcd class by multiples, including non-squarefree levels. -/
theorem gcd_gate (hm : 0 < m) (hh : h ∣ m) (k : ℕ) :
    (if k.gcd m = h then (1:ℂ) else 0) =
      ∑ g ∈ (m/h).divisors with g*h ∣ k, (moebius g : ℂ) := by
  have hh' := Nat.pos_of_dvd_of_pos hh hm
  by_cases hk : h ∣ k
  · have hs : k.gcd m = h ↔ (k/h).Coprime (m/h) := by
      have ht := Nat.gcd_mul_right (k/h) h (m/h)
      rw [Nat.div_mul_cancel hk,Nat.div_mul_cancel hh] at ht
      rw [ht,Nat.coprime_iff_gcd_eq_one]
      exact ⟨fun h₀ => Nat.eq_of_mul_eq_mul_right hh' (h₀.trans (one_mul h).symm),
        fun h₀ => by rw [h₀,one_mul]⟩
    simp only [hs]
    rw [← moebius_coprime (Nat.div_pos (Nat.le_of_dvd hm hh) hh').ne']
    congr 1
    ext g
    simp only [mem_filter]
    refine and_congr_right (fun _ => ?_)
    rw [Nat.dvd_div_iff_mul_dvd hk, mul_comm]
  · have hg : k.gcd m ≠ h := fun he => hk (he ▸ Nat.gcd_dvd_left k m)
    rw [ite_eq_right hg,filter_eq_empty_iff.mpr (fun _ _ he =>
      hk (dvd_trans (dvd_mul_left _ _) he)),sum_empty]



def gate (m h k : ℕ) : ℂ := if k.gcd m = h then 1 else 0

omit [NeZero q] in
theorem gate_sum (hm : 0 < m) (hh : h ∣ m) (χ : DC q) (j : ℕ) :
    ∑ k ∈ Icc 1 j, gate m h k * conj (χ k) =
      ∑ g ∈ (m/h).divisors, (moebius g : ℂ) *
        ∑ k ∈ Icc 1 j with g*h ∣ k, conj (χ k) := by
  simp only [gate,gcd_gate hm hh,sum_filter,sum_mul,mul_sum,ite_mul,mul_ite,
    zero_mul,mul_zero]
  rw [sum_comm]

theorem primitive_gate (hq : q ≠ 1) (hH : 1 ≤ H) (hj : (j:ℝ) ≤ H) (hm : 0 < m)
    (hh : h ∣ m) (hK : ((m/h).divisors.card : ℝ) ≤ K) :
    ∑ χ ∈ primitive q, ‖∑ k ∈ Icc 1 j, gate m h k * conj (χ k)‖^2 ≤
      K^2*(32*q*H) := by
  simp_rw [gate_sum hm hh]
  apply sum_sq_const (by positivity) hK
  intro g hg
  have hd := Nat.mul_pos (Nat.pos_of_mem_divisors hg) (Nat.pos_of_dvd_of_pos hh hm)
  apply le_trans _ (primitive_multiples hq hH hj hd)
  refine sum_le_sum fun χ _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_moebius_le _)



/-- A column of the smooth cutoff with controlled differences on [1,H]. -/
structure Column (H A : ℝ) (w : ℕ → ℂ) : Prop where
  nn : 0 ≤ A
  point : ∀ i ∈ initial H, ‖w i‖ ≤ A
  step : ∀ i ∈ Ico 1 ⌊H⌋₊, ‖w i - w (i+1)‖ ≤ A/H

def shortSum (H : ℝ) (m h : ℕ) (w : ℕ → ℂ) (χ : DC q) : ℂ :=
  ∑ k ∈ initial H, w k * (gate m h k * conj (χ k))

omit [NeZero q] in
theorem shortSum_abel (H : ℝ) (m h : ℕ) (w : ℕ → ℂ) (χ : DC q) :
    shortSum H m h w χ =
      ∑ j ∈ initial H, edge ⌊H⌋₊ w j * ∑ k ∈ Icc 1 j, gate m h k * conj (χ k) :=
  by_prefix _ w (fun k => gate m h k * conj (χ k))

theorem Column.bound {A : ℝ} {w : ℕ → ℂ} (hw : Column H A w) (hq : q ≠ 1)
    (hH : 1 ≤ H) (hm : 0 < m) (hh : h ∣ m) (hK : ((m/h).divisors.card : ℝ) ≤ K) :
    ∑ χ ∈ primitive q, ‖shortSum H m h w χ‖^2 ≤
      (2*A)^2*(K^2*(32*q*H)) := by
  have ha := hw.nn
  have hH' := zero_lt_one.trans_le hH
  have hs : (∑ j ∈ initial H, if j = ⌊H⌋₊ then A else A/H) ≤ 2*A := by
    apply (uniform_total (by positivity : 0 ≤ A/H) ha hH'.le (Nat.floor_le hH'.le)).trans_eq
    rw [mul_div_cancel₀ _ hH'.ne',two_mul]
  simp_rw [shortSum_abel]
  apply sum_sq_le (by positivity) (fun j _ => by split <;> positivity) hs
  intro j hj
  apply scale_sq _ (primitive_gate hq hH (within_initial _ _ hj).2 hm hh hK)
  intro χ _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold edge
  split
  · exact hw.point j hj
  · exact hw.step j (mem_Ico.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.lt_of_ne ‹_›⟩)



end Exc

end Mixed

end
end PrimeVariance
