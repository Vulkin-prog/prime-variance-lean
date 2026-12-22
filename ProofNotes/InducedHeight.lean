module

public import ProofNotes.InducedNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The loss of height in passing to a nearby conductor -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.AtOne
@[expose] public section

open Mixed Fractional Unweighted
variable {q d k n : ℕ} {σ : Sign} {X Y K H T R L C M D E b c a u v t y Z ρ η δ ε κ : ℝ}
variable {f : ℝ → ℂ}

variable {γ : ℝ}

theorem power_choice (hd : 0 < δ) (he : 0 < ε) (E : ℝ) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1/2 ∧ γ ≤ δ/2 ∧ √γ*√E ≤ ε/4 := by
  let a := (ε/4)/(√E+1)
  have ha : 0 < a := by unfold a; positivity
  let γ := min (min (1/4) (δ/2)) (a^2)
  have hl : γ ≤ 1/4 := (min_le_left _ _).trans (min_le_left _ _)
  have hu : γ ≤ δ/2 := (min_le_left _ _).trans (min_le_right _ _)
  have ht : √γ ≤ a := (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq ha.le)
  refine ⟨γ, by unfold γ; positivity, by linarith, hu, ?_⟩
  have hh : a*(√E+1) = ε/4 := div_mul_cancel₀ _ (by positivity)
  linarith [mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg E)]

theorem positive_range (hk : 2 ≤ k) (hx : 1 < X) (hq : 0 < q)
    (hu : (q:ℝ) ≤ X) (hh : 0 ≤ height k q X) (hg : γ < 1/2) :
    √X ≤ q ∧ 1 < (q:ℝ)/X^γ := by
  have hn := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hq' := (height_range hk hx hq hu hh).2
  have he : X^(1/2:ℝ) ≤ q := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_rpow hn]
    linarith [mul_nonneg hh hl.le]
  exact ⟨by rwa [Real.sqrt_eq_rpow], (one_lt_div (by positivity)).mpr
    ((Real.rpow_lt_rpow_of_exponent_lt hx hg).trans_le he)⟩

theorem height_drop (hk : 2 ≤ k) (hx : 1 < X) (hq : 0 < q)
    (hg : 0 < γ) (hl : (q:ℝ)/X^γ ≤ d) :
    height k q X ≤ height k d X + γ := by
  have hp := zero_lt_one.trans hx
  have hd := (by positivity : 0 < (q:ℝ)/X^γ).trans_le hl
  have h := Real.log_le_log (by positivity) hl
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow hp] at h
  have hh : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hr := Real.log_pos hx
  have hu : (1:ℝ)+1/k ≤ 2 := by linarith [one_div_le_one_div_of_le zero_lt_one hh]
  have hw := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 1+1/k by positivity)
  have hs := mul_le_mul_of_nonneg_right hu (show 0 ≤ γ*Real.log X by positivity)
  apply le_of_mul_le_mul_right _ hr
  linarith only [hw,hs,height_eq (k := k) (q := q) hx,height_eq (k := k) (q := d) hx]

theorem factor_le (E : ℝ) (hh : height k q X ≤ 1) : factor k q X E ≤ √E := by
  have ht := (Real.sqrt_le_sqrt hh).trans_eq Real.sqrt_one
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _)
    (div_le_one_of_le₀ (ht.trans (factorialRoot_one _)) (factorialRoot_pos _).le)

theorem factor_drop (hf : 0 ≤ height k q X) (hh : 0 ≤ height k d X)
    (hg : 0 ≤ γ) (h : height k q X ≤ height k d X + γ) (E : ℝ) :
    factor k q X E ≤ factor k d X E + √γ*√E := by
  have ht : √(height k q X) ≤ √(height k d X)+√γ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hf,add_sq,Real.sq_sqrt hh,Real.sq_sqrt hg]
    linarith only [h,show 0 ≤ 2 * √(height k d X) * √γ by positivity]
  have hu := div_le_div_of_nonneg_right ht (factorialRoot_pos k).le
  rw [add_div] at hu
  have hv := div_le_self (Real.sqrt_nonneg γ) (factorialRoot_one k)
  rw [factor,factor,← add_mul]
  exact mul_le_mul_of_nonneg_right (hu.trans (add_le_add le_rfl hv)) (by positivity)

/-- The factor, tolerance and height threshold are retained. The auxiliary
power may depend on the weight, not on the modulus or its factorization. -/
theorem induce (hk : 2 ≤ k) {F : Sums} (hp : portable F)
    (ht : primitiveLower k F E) : partLower k F E := by
  intro δ ε hd he
  obtain ⟨γ,hγ,hl,hδ,hε⟩ := power_choice hd he E
  let κ := γ/3
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨C,hC,hc⟩ := hp
  filter_upwards [ht (δ/2) (ε/4) (by positivity) (by positivity),
    hc,absorb_error C (half_pos he),bounds_range hκ,
    (tendsto_rpow_atTop hκ).eventually (eventually_gt_atTop 2),
    (tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop (2*√E/(ε/4))),
    Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop 2),
    eventually_gt_atTop (1:ℝ)] with X hm hu hb hs hK hK' hx' hx q hq hq' hh σ
  have hn := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have hpos := NeZero.pos q
  obtain ⟨hxq,hcut⟩ := positive_range hk hx hpos hq' (hd.le.trans hh) hl
  have hq₂ : 2 < q := by exact_mod_cast hx'.trans_le hxq
  have hpow : (X^κ)^3 ≤ X^γ := by
    rw [← Real.rpow_mul_natCast hn.le,show κ*((3:ℕ):ℝ)=γ by unfold κ; norm_num]
  let N := √(X * Real.log X)
  have hN : 0 < N := by unfold N; positivity
  by_cases hv : factor k q X E ≤ ε
  · exact (mul_nonpos_of_nonneg_of_nonpos hN.le (sub_nonpos.mpr hv)).trans
      (part_nonneg _ _ _ _)
  let u := N*(factor k q X E - 3*ε/4)
  have hv' : 0 < factor k q X E - 3*ε/4 := by linarith
  have hu' : 0 < u := mul_pos hN hv'
  have hk' : 0 < k := by omega
  apply le_trans _ (norm_transfer hk' hs hK hq' hq₂ hcut hpow σ (F X q) hu'.le ?_)
  · have hj := factor_le E (height_range hk hx hpos hq' (hd.le.trans hh)).1
    have hu₂ : 2/X^κ*(factor k q X E-3*ε/4) ≤ ε/4 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hs.pos]
      linarith only [hj,he,(div_le_iff₀ (by positivity : 0 < ε/4)).mp hK']
    change N*_ ≤ _
    rw [show (1-2/X^κ)*u = N*((1-2/X^κ)*(factor k q X E-3*ε/4)) by unfold u; ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [hu₂]) hN.le
  · intro d _ hd' h₁ h₄
    have h₂ : (d:ℝ) ≤ X := (Nat.cast_le.mpr (Nat.le_of_dvd hpos hd')).trans hq'
    have h₃ := height_drop hk hx hpos hγ h₁
    have hht : δ/2 ≤ height k d X := by linarith
    have hfa := factor_drop (hd.le.trans hh) ((half_pos hd).le.trans hht) hγ.le h₃ E
    have hsum := hm h₂ h₄ hht σ
    have hpert := norm_perturbation hk' (show 0 ≤ C*√X by positivity)
      (σ := σ) (F X d) (fun ψ => F X q (DirichletCharacter.changeLevel hd' ψ)) (hu hq' hd')
    have hwidth : factor k q X E - 3*ε/4 ≤ (factor k d X E - ε/4) - ε/2/2 :=
      by linarith only [hfa,hε]
    apply (mul_le_mul_of_nonneg_left hwidth hN.le).trans
    unfold N
    rw [mul_sub]
    linarith only [hsum,hb,hpert]

end
end PrimeVariance.AtOne
