module

public import PrimeVariance.MixedMoment
public import PrimeVariance.BandError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact arithmetic factor on the prime diagonal -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

variable {d n : ℕ} {K X P : ℝ} {a : ℕ → ℂ} {I N : Finset ℕ}

/-- A sharp term has magnitude at most one everywhere. -/
theorem sharp_ram_le (hd : Squarefree d) (m : ℤ) :
    ‖sharp d * ramanujan d m‖ ≤ 1 := by
  have hd' := Nat.pos_of_ne_zero hd.ne_zero
  have ht := Nat.totient_pos.mpr hd'
  rw [norm_mul,sharp_norm hd]
  exact (mul_le_mul_of_nonneg_left (ramanujan_norm_le hd' m)
    (show (0:ℝ) ≤ 1 / d.totient by positivity)).trans_eq (by field_simp)

theorem sharp_ram_unit (hd : Squarefree d) (hn : n.Coprime d) :
    conj (sharp d * ramanujan d n) = ↑(1 / (d.totient : ℝ)) := by
  have hn' : d.Coprime (n : ℤ).natAbs := by simpa using hn.symm
  have hm : (moebius d : ℂ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hd
  rw [ramanujan_unit hd.ne_zero hn',sharp,div_mul_eq_mul_div,← sq,hm]
  simp

theorem single_signal (h : Bounds X K) (hN : Within N X) (hd : Squarefree d)
    (hdX : (d : ℝ) ≤ X) (ha : ∀ n ∈ N, ‖a n‖ ≤ K) :
    ‖(∑ n ∈ N, mangoldtWeight a n * conj (sharp d * ramanujan d n)) -
      (∑ n ∈ N, mangoldtWeight a n * ↑(1 / (d.totient : ℝ)))‖ ≤ 2*K^2 := by
  have hk := h.pos
  have hd' := Nat.pos_of_ne_zero hd.ne_zero
  have ht := Nat.totient_pos.mpr hd'
  apply le_trans (excluded_error h.scale (fun n hn => (hN n hn).2) hd'
    (by positivity : 0 ≤ 2*K) ?_ ?_) ?_
  rotate_left 2
  · have hs := hdX.trans (le_self_pow₀ h.scale (by decide : 2 ≠ 0))
    exact (mul_le_mul_of_nonneg_right (h.excluded hd' hs)
      (by positivity : 0 ≤ 2*K)).trans_eq (by ring)
  · intro n _ hn
    rw [sharp_ram_unit hd hn]
  · intro n hn _
    have hl := vonMangoldt_nonneg (n := n)
    have h₁ : ‖conj (sharp d * ramanujan d n)‖ ≤ 1 := by
      rw [Complex.norm_conj]; exact sharp_ram_le hd _
    have h₂ : ‖(↑(1 / (d.totient : ℝ)) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact div_le_self zero_le_one (by exact_mod_cast ht)
    rw [← mul_sub,norm_mul,mangoldt_norm]
    have hu := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (ha n hn) hl)
      hu (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem arithmetic_signal (h : Bounds X K) (hN : Within N X) (hP : 0 ≤ P) (hPX : P ≤ X)
    (hI : Within I P) (hs : ∀ d ∈ I, Squarefree d) (ha : ∀ n ∈ N, ‖a n‖ ≤ K) :
    ‖(∑ n ∈ N, mangoldtWeight a n * conj (testWeight I sharp n)) -
      (bandMass I : ℂ) * ∑ n ∈ N, mangoldtWeight a n‖ ≤ 2*P*K^2 := by
  have hk := h.pos
  unfold testWeight bandMass
  rw [Complex.ofReal_sum,mul_comm (∑ _ ∈ I, _)]
  simp only [map_sum,mul_sum]
  conv_lhs =>
    arg 1
    lhs
    rw [sum_comm]
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _d ∈ I, 2*K^2 := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
      rw [sum_mul]
      exact single_signal h hN (hs d hd) ((hI _ hd).2.trans hPX) ha
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (card_within hI hP)
        (by positivity : 0 ≤ 2*K^2)).trans_eq (by ring)

end Mixed

end
end PrimeVariance
