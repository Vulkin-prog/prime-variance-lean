module

public import ProofNotes.InducedWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The second moment restricted to either parity of all characters -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.AtOne
@[expose] public section

open Mixed Fractional Unweighted
variable {q d k n : ℕ} {σ : Sign} {X Y K H T R L C M D E b c a u v t y Z ρ η δ ε κ : ℝ}
variable {f : ℝ → ℂ}

open Endpoints Pairs
variable {x B : ℝ} {S : Finset ℕ} {m : ℕ} {w : ℕ → ℝ} {z : ℕ → ℂ}

theorem gram_sign (σ : Sign) (x y : ZMod q) :
    gram (allSigns q σ) x y =
      (gram univ x y + σ.val * gram univ x (-y)) / 2 := by
  simp only [gram,allSigns,sum_filter,mul_sum,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun χ _ => ?_
  rw [← one_mul (conj (χ x) * χ y), ← zero_mul (conj (χ x) * χ y), ← ite_mul,
    parity_weight, ← neg_one_mul y, map_mul]
  ring

theorem single_coeff [NeZero q] (hn : n ∈ units q S) (hm : m ∈ units q S)
    (hu : 0 ≤ w n) (hv : 0 ≤ w m) (σ : Sign) :
    w n*w m*coeff q (allSigns q σ) n m ≤
      (q.totient:ℝ)*(same q w n m + reflected q w n m) := by
  rw [coeff,gram_sign,← Units.val_neg,gram_all,gram_all,norm_div,Complex.norm_ofNat]
  have he : residue q n = residue q m ↔ (n:ZMod q) = m := by
    rw [← Units.val_inj,residue_eq hn,residue_eq hm]
  have he' : residue q n = -residue q m ↔ (n:ZMod q) = -(m:ZMod q) := by
    rw [← Units.val_inj,residue_eq hn,Units.val_neg,residue_eq hm]
  apply (mul_le_mul_of_nonneg_left ((half_le_self (norm_nonneg _)).trans (norm_add_le _ _))
    (mul_nonneg hu hv)).trans
  rw [norm_mul,Sign.norm,one_mul]
  simp only [he,he',same,reflected]
  split_ifs <;> simp only [Complex.norm_natCast,norm_zero] <;> exact le_of_eq (by ring)

theorem part_difference (q : ℕ) [NeZero q] (hq : 2 < q) (σ : Sign)
    (hc : ∀ n ∈ S, ‖z n‖ ≤ B*w n) :
    |(∑ χ ∈ part q σ, ‖evalSum S z χ‖^2) - halfMass q * diagonal q S z| ≤
      B^2 * (∑ n ∈ units q S, ∑ m ∈ (units q S).erase n, w n*w m*coeff q (allSigns q σ) n m)
        + B^2 * (∑ n ∈ S, w n)^2 := by
  have he := offdiag (allSigns q σ) hc
  rw [all_card q hq σ] at he
  unfold part
  by_cases h : (1:DC q) ∈ allSigns q σ
  · rw [sum_erase_eq_sub h,sub_right_comm]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (sq_nonneg ‖evalSum S z (1 : DC q)‖)]
    exact add_le_add he (principal_le q hc)
  · rw [erase_eq_of_notMem h]
    exact he.trans (le_add_of_nonneg_right (by positivity))

theorem sign_comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ {x B : ℝ} {w : ℕ → ℝ} {z : ℕ → ℂ},
      Window x Z → allowed (x+Z) (interval x Z) w → (∀ n ∈ interval x Z, ‖z n‖ ≤ B*w n) →
      ∀ q : ℕ, ∀ [NeZero q], 2 < q → (q:ℝ) ≤ Z → ∀ σ,
        |(∑ χ ∈ part q σ, ‖evalSum (interval x Z) z χ‖^2) -
            halfMass q * liftedMass q (evalSum (interval x Z) z)| ≤
          B^2 * C * Z^2 * (1+Real.log (Real.log Z)) := by
  obtain ⟨C,hC,h⟩ := one_level
  refine ⟨C+(Cdiff+72+Cclass/2),by linarith [Cclass_pos,Cdiff_nonneg],?_⟩
  filter_upwards [h,square_weight,class_comparison,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ))] with Z ht hp hb hl x B w z t hw hc q hq hq' hu σ
  have hn := Real.log_nonneg hl
  have hs := units_sub q (interval x Z)
  have he := part_difference q hq' σ hc
  have hf := sum_le_sum (s := units q (interval x Z)) fun n hen =>
    sum_le_sum (s := (units q (interval x Z)).erase n) fun m hem =>
      single_coeff hen (mem_erase.mp hem).2
        (hw.2 n (hs hen)).1 (hw.2 m (hs (mem_erase.mp hem).2)).1 σ
  have hg := he.trans (add_le_add (mul_le_mul_of_nonneg_left (hf.trans (ht t hw hs q hu))
    (sq_nonneg B)) (mul_le_mul_of_nonneg_left (hp t hw (Subset.refl _)) (sq_nonneg B)))
  apply (abs_sub_le _ (halfMass q * diagonal q (interval x Z) z) _).trans
  rw [← mul_sub,abs_mul,abs_of_pos (half_pos' q),abs_sub_comm (Endpoints.diagonal q _ _)]
  apply (add_le_add hg (mul_le_mul_of_nonneg_left (hb t hw hc q) (half_pos' q).le)).trans
  have hk := totient_pos q
  rw [halfMass,show q.totient / (2:ℝ) * (B^2 * Cclass * Z^2 / q.totient) =
      B^2 * Cclass * Z^2 / 2 by field_simp]
  have hdiff := Cdiff_nonneg
  have := Cclass_pos
  linarith only [show 0 ≤ B^2*(Cdiff+72+Cclass/2)*Z^2*Real.log (Real.log Z) by positivity]

end
end PrimeVariance.AtOne
