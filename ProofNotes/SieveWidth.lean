module

public import ProofNotes.JointAverage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A lower width on arbitrary sets using the direct sieve alone -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Exceptions.Direct
@[expose] public section

open Mixed Vaughan Mixed.Exc Unweighted Sift

variable {X Q P δ ε b ν u v r a B : ℝ} {q : ℕ} {f : ℝ → ℂ}

variable {η L R t : ℝ}

/-- Largest allowed logarithm of P at logarithmic budget R,
inverting the two direct estimates. Below L/3 use the individual result. -/
def cutoff (L R : ℝ) :=
  min (L/2) (max R (min (L/4+R/2) (3*L/10+R/4)))

theorem cutoff_iff :
    t ≤ cutoff L R ↔
      t ≤ L/2 ∧ min t (max (2*t-L/2) (4*t-6*L/5)) ≤ R := by
  simp only [cutoff, le_min_iff, le_max_iff, min_le_iff, max_le_iff]
  constructor
  · rintro ⟨hl, h | ⟨hu,hv⟩⟩
    · exact ⟨hl, Or.inl h⟩
    · exact ⟨hl, Or.inr ⟨by linarith, by linarith⟩⟩
  · rintro ⟨hl, h | ⟨hu,hv⟩⟩
    · exact ⟨hl, Or.inl h⟩
    · exact ⟨hl, Or.inr ⟨by linarith, by linarith⟩⟩

theorem cutoff_mono (L : ℝ) (hr : u ≤ v) : cutoff L u ≤ cutoff L v :=
  min_le_min le_rfl (max_le_max hr (min_le_min (by linarith) (by linarith)))

theorem cutoff_shift (h : 0 ≤ t) : cutoff L R - t ≤ cutoff L (R-t) := by
  apply cutoff_iff.mpr
  obtain ⟨hl,hu⟩ := cutoff_iff.mp (le_rfl : cutoff L R ≤ _)
  refine ⟨by linarith,?_⟩
  rw [min_le_iff,max_le_iff] at hu ⊢
  rcases hu with hs | ⟨hs,ht⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith,by linarith⟩

theorem best_le_exp (hx : 1 < X) (hp : 0 < P) (hu : X^(1/3:ℝ) ≤ P)
    (ht : Real.log P ≤ cutoff (Real.log X) R) :
    best X P ≤ Real.exp R := by
  have hn := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have he := (cutoff_iff.mp ht).2
  rw [min_le_iff,max_le_iff] at he
  rcases he with h | ⟨ha,hb⟩
  · exact (best_le _ _).trans ((Real.log_le_iff_le_exp hp).mp h)
  let v := Real.log P / Real.log X
  have hv : v * Real.log X = Real.log P := div_mul_cancel₀ _ hL.ne'
  have hl : 1/3 ≤ v := by
    rw [← Real.log_le_log_iff (by positivity) hp,Real.log_rpow hn] at hu
    exact (le_div_iff₀ hL).mpr hu
  have hh : P ≤ X^v := by
    rw [← Real.log_le_log_iff hp (by positivity),Real.log_rpow hn,hv]
  apply (best_power hx hp hl hh).trans
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_rpow hn,linearPower,
    max_mul_of_nonneg _ _ hL.le]
  apply max_le <;> linarith only [hv,ha,hb]

theorem cube_small (s : Exc.Scales X Q P δ) (hp : P ≤ X^(1/3:ℝ)) : P^2 ≤ Q := by
  have hn := s.Xpos
  have hP := zero_lt_one.trans_le s.Pone
  apply le_of_mul_le_mul_left _ hP
  calc
    _ = P^3 := by ring
    _ ≤ (X^(1/3:ℝ))^3 := by gcongr
    _ ≤ X^(1+δ) := by
      rw [← Real.rpow_mul_natCast hn.le]
      exact Real.rpow_le_rpow_of_exponent_le s.height (by push_cast; linarith [s.margin])
    _ ≤ _ := min_width s

theorem sieve_together (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hd : 0 < δ) (he : 0 < ε) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, DirectCount E X P ν ∧
        ∀ {q : ℕ} [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          joint f q X (Real.log (P*Q/X)) ε := by
  filter_upwards [three_conventions hd he (half_pos hn),Sift.direct_weighted hf hd he (half_pos hn),
    (tendsto_rpow_atTop (half_pos hn)).eventually (eventually_ge_atTop 2)]
    with X ht hf' hx Q P s
  obtain ⟨D,hD,hd'⟩ := ht s
  obtain ⟨E,hE,he'⟩ := hf' s
  refine ⟨D ∪ E,hD.union hE s.height s.Pone hx,?_⟩
  intro q hq h₁ h₂ ho
  obtain ⟨h₃,h₄⟩ := not_or.mp (mt mem_union.mpr ho)
  exact ⟨hd' h₁ h₂ h₃,he' h₁ h₂ h₄⟩

theorem sieve_at_cutoff (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hd : 0 < δ) (he : 0 < ε) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P R : ℝ}, Exc.Scales X Q P δ →
      Real.log P ≤ cutoff (Real.log X) R →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ X^ν * Real.exp R ∧
        ∀ {q : ℕ} [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          joint f q X (Real.log (P*Q/X)) ε := by
  filter_upwards [sieve_together hf hd he hn, individual hf (half_pos hd) he,
    eventually_gt_atTop (1:ℝ)] with X ht hi hx Q P R s hu
  have hn' := zero_lt_one.trans hx
  rcases le_total P (X^(1/3:ℝ)) with hp | hp
  · refine ⟨∅,by simp only [card_empty,Nat.cast_zero]; positivity,?_⟩
    intro q hq h₁ h₂ _
    have hs := small_cutoff s (cube_small s hp) h₁
    exact smaller_width hx.le hs.2 (hi hs.1 h₂)
  obtain ⟨E,hE,hm⟩ := ht s
  exact ⟨E,le_trans hE (mul_le_mul_of_nonneg_left
    (best_le_exp hx (zero_lt_one.trans_le s.Pone) hp hu) (by positivity)),hm⟩

/-- Assign the same count budget to the whole tail. The case P³ ≤ X
is important here, as the graph of the interpolation starts at 1/3. -/
theorem squeeze (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hb : 0 < b) (he : b < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P B : ℝ}, 0 < Q → Q ≤ X → 0 < P → 0 < B →
      Real.log P ≤ cutoff (Real.log X) (Real.log B) →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ B/X^b ∧
        ∀ {q : ℕ} [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          joint f q X (Real.log (P*Q/X)-ε*Real.log X) 0 := by
  let a := (ε-b)/2
  have ha : 0 < a := by unfold a; linarith
  obtain ⟨η,hη,hr⟩ := normalize f ha
  filter_upwards [sieve_at_cutoff hf ha hη ha,eventually_ge_atTop (1:ℝ)]
    with X ht hx Q P B hq hu hp hB hc
  have hn := zero_lt_one.trans_le hx
  by_cases hl : X^(1+ε) ≤ P*Q
  · have hs : P ≤ √X := by
      rw [← Real.log_le_log_iff hp (by positivity),Real.log_sqrt hn.le]
      exact hc.trans (min_le_left _ _)
    have s := adjusted hx hq hu hp hs ha (by unfold a; linarith) hl
    have hh : Real.log (P/X^(ε-a)) ≤ cutoff (Real.log X) (Real.log B-(ε-a)*Real.log X) := by
      rw [Real.log_div hp.ne' (by positivity),Real.log_rpow hn]
      exact (sub_le_sub hc le_rfl).trans
        (cutoff_shift (mul_nonneg (by unfold a; linarith) (Real.log_nonneg hx)))
    obtain ⟨E,hE,hm⟩ := ht s hh
    refine ⟨E,hE.trans (le_of_eq ?_),?_⟩
    · rw [← Real.log_rpow hn,Real.exp_sub,Real.exp_log hB,Real.exp_log (by positivity)]
      have hpow : X^(ε-a) = X^a * X^b := by
        rw [← Real.rpow_add hn,show ε-a=a+b by unfold a;ring]
      rw [hpow]
      field_simp
    · intro q hq₀ h₁ h₂ ho
      have hh' := hr hx (hm h₁ h₂ ho)
      rw [div_mul_eq_mul_div,div_right_comm,
        Real.log_div (by positivity) (by positivity),Real.log_rpow hn] at hh'
      convert hh' using 1
      ring
  · refine ⟨∅,by simp only [card_empty,Nat.cast_zero]; positivity,?_⟩
    intro q hq₀ _ _ _
    apply smaller_width hx _ (zero_bound f q X)
    apply sub_nonpos.mpr
    rw [← Real.log_rpow hn]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hn,← Real.rpow_add_one hn.ne',add_comm ε]
    exact le_of_not_ge hl

end
end PrimeVariance.Exceptions.Direct
