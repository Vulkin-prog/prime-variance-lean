module

public import PrimeVariance.ShiftSupport
public import PrimeVariance.ShiftInterval
public import PrimeVariance.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Counting translated Poisson frequencies -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
namespace Smooth
@[expose] public section

variable {X Y K T R : ℝ} {a b d : ℕ} {m n : ℤ}

def windows (X Y T : ℝ) : Finset ℤ :=
  Mixed.shortWindow (-2*Y) Y X 1 ∪
  Mixed.shortWindow (2*T*Y-2*Y) Y X 1 ∪
  Mixed.shortWindow (-2*T*Y-2*Y) Y X 1

theorem mem_windows (hm : m ∈ windows X Y T) : m ≠ 0 ∧ (m.natAbs : ℝ) ≤ X^2 := by
  simp only [windows,mem_union] at hm
  rcases hm with (h|h)|h <;> simpa only [Nat.cast_one, mul_one] using (mem_filter.mp h).2

theorem windows_card (h : 1 ≤ Y) (X T : ℝ) : ((windows X Y T).card : ℝ) ≤ 18*Y := by
  have hc (y : ℝ) : ((Mixed.shortWindow y Y X 1).card : ℝ) ≤ 6*Y := by
    simpa only [Nat.cast_one,div_one] using
      (Mixed.strip_window (by decide : 0 < 1) (by simpa using h : ((1 : ℕ):ℝ) ≤ Y) y X).card
  unfold windows
  apply (Nat.cast_le.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]
  apply (add_le_add (Nat.cast_le.mpr (card_union_le _ _)) (hc _)).trans
  rw [Nat.cast_add]
  exact (add_le_add_left (add_le_add (hc _) (hc _)) _).trans_eq (by ring)

theorem in_windows (hY : 0 ≤ Y) (hT : 0 ≤ T) (hX : 4*Y ≤ X^2) (hTX : 4*T*Y ≤ X^2)
    (hm : m ≠ 0) (h : |(m:ℝ)| ≤ 2*Y ∨ |(m:ℝ) - 2*T*Y| ≤ 2*Y ∨
      |(m:ℝ) + 2*T*Y| ≤ 2*Y) : m ∈ windows X Y T := by
  have hw (y : ℝ) (hy : |y| ≤ X^2 / 2) (hv : |(m:ℝ) - y| ≤ 2*Y) :
      m ∈ Mixed.shortWindow (y-2*Y) Y X 1 := by
    rw [abs_le] at hy hv
    refine mem_filter.mpr ⟨Mixed.in_strip (by decide : 0 < 1) ?_ ?_, ?_⟩
    · simp only [Nat.cast_one,mul_one]; linarith
    · simp only [Nat.cast_one,mul_one]; linarith
    · simp only [Nat.cast_one, mul_one]
      refine ⟨hm,?_⟩
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs,abs_le]
      constructor <;> linarith
  have ht : |2*T*Y| ≤ X^2 / 2 := by rw [abs_of_nonneg (by positivity)]; linarith
  simp only [windows,mem_union]
  rcases h with h|h|h
  · left; left
    simpa only [zero_sub, neg_mul] using hw 0 (by rw [abs_zero]; positivity) (by simpa using h)
  · exact .inl (.inr (hw _ ht h))
  · right
    simpa only [neg_mul] using hw (-(2*T*Y)) (by rwa [abs_neg]) (by rwa [sub_neg_eq_add])

/-- Count by the product n*d. A fixed nonzero product admits at most τ(|n*d|) choices of d. -/
def hits (X Y T : ℝ) (d : ℕ) : ℝ :=
  ∑ m ∈ windows X Y T, if d ∣ m.natAbs then (1:ℝ) else 0

theorem hits_nonneg (X Y T : ℝ) (d : ℕ) : 0 ≤ hits X Y T d :=
  sum_nonneg fun _ _ => by split <;> simp

theorem hits_sum (h : Cost.Control X K) (hY : 1 ≤ Y) (T : ℝ) (s : Finset ℕ) :
    ∑ d ∈ s, hits X Y T d ≤ 18*Y*K := by
  unfold hits
  rw [sum_comm]
  apply (sum_le_sum (g := fun _ => K) ?_).trans
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (windows_card hY X T) (zero_le_one.trans h.one)
  · intro m hm
    obtain ⟨hn,hb⟩ := mem_windows hm
    have hn' := Int.natAbs_pos.mpr hn
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply (Nat.cast_le.mpr (card_le_card ?_)).trans (h.tau hn' hb)
    exact fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn'.ne'⟩

theorem tsum_hits {f : ℤ → ℂ} {B : ℝ} (hd : 0 < d)
    (hs : ∀ n : ℤ, f n ≠ 0 → n * (d:ℤ) ∈ windows X Y T) (hb : ∀ n, ‖f n‖ ≤ B) :
    ‖∑' n, f n‖ ≤ hits X Y T d * B := by
  let g (n : ℤ) := n * d
  have hi : Function.Injective g := fun _ _ he => mul_right_cancel₀ (by positivity : (d:ℤ) ≠ 0) he
  let s := (windows X Y T).preimage g hi.injOn
  have hc : s.card ≤ ((windows X Y T).filter fun m => d ∣ m.natAbs).card := by
    refine card_le_card_of_injOn g (fun n hn => ?_) hi.injOn
    exact mem_filter.mpr ⟨mem_preimage.mp hn,Int.natCast_dvd.mp (dvd_mul_left _ _)⟩
  rw [tsum_eq_sum (s := s) (fun n hn => by
    by_contra hf; exact hn (mem_preimage.mpr (hs n hf))), hits, ← sum_filter, sum_const,
    nsmul_eq_mul,mul_one]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun n _ => hb n)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) ((norm_nonneg _).trans (hb 0))

theorem shift_peak {Φ : 𝓢(ℝ, ℂ)} (hΦ : Mixed.Cutoff Φ 1) (hT : 0 ≤ T)
    (hY : 0 < Y) (hX : 4*Y ≤ X^2) (hTX : 4*T*Y ≤ X^2) (hd : 0 < d)
    (σ : Sign) (hn : n ≠ 0)
    (hf : 𝓕 (square (G σ (shift Φ T))) (n / (Y / d)) ≠ 0) :
    n * (d:ℤ) ∈ windows X Y T := by
  refine in_windows hY.le hT hX hTX (mul_ne_zero hn (by positivity)) ?_
  rw [Int.cast_mul,Int.cast_natCast]
  rw [div_div_eq_mul_div] at hf
  rcases three_windows hΦ hf with h|h|h
  · left
    rwa [abs_div,abs_of_pos hY,div_le_iff₀ hY] at h
  · right; left
    rwa [div_sub' hY.ne',mul_comm Y (2*T),abs_div,abs_of_pos hY,div_le_iff₀ hY] at h
  · right; right
    rwa [div_add' _ _ _ hY.ne',abs_div,abs_of_pos hY,div_le_iff₀ hY] at h

theorem shift_sample {Φ : 𝓢(ℝ, ℂ)} (hΦ : Mixed.Cutoff Φ 1) (hT : 0 ≤ T)
    (hY : 0 < Y) (hX : 4*Y ≤ X^2) (hTX : 4*T*Y ≤ X^2) (hd : 0 < d) (σ : Sign) :
    let u := Y / d
    let W := square (G σ (shift Φ T))
    ‖(∑' n : ℤ, W (n*u)) - ((u⁻¹ : ℝ) : ℂ) * ∫ v, W v‖ ≤
      u⁻¹ * (hits X Y T d * (2*energy Φ)) := by
  intro u W
  have hu : 0 < u := by unfold u; positivity
  have hp := poisson W hu 0
  simp only [zero_add, mul_zero, phase_zero, mul_one, tsum_mul_left, mul_comm u (_ : ℝ)] at hp
  rw [hp, ← fourier_at_zero,← mul_sub, norm_mul, Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hu), (summable_scaled (𝓕 W) hu.ne').tsum_eq_add_tsum_ite 0,
    Int.cast_zero,zero_div,add_sub_cancel_left]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hu).le
  refine tsum_hits hd (fun n hn => ?_) (fun n => ?_)
  · by_cases he : n = 0
    · simp [he] at hn
    · apply shift_peak hΦ hT hY hX hTX hd σ he
      simpa only [ite_eq_right he] using hn
  · split
    · rw [norm_zero]
      exact mul_nonneg (by norm_num) (energy_nonneg _)
    · exact (norm_fourier_square _ _).trans_eq (energy_shift_G hΦ hT σ)


end
end Smooth
end PrimeVariance
