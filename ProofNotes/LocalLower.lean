module

public import ProofNotes.LocalPair
public import ProofNotes.CountingMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the translated test to the lifted mass for prime counts -/

open Finset Filter ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Mixed Vaughan

variable {X x Z U P₀ P δ ε η : ℝ} {q : ℕ} {σ : Sign} {Φ : 𝓢(ℝ,ℂ)}

theorem length_min (hd : 0 < δ) (h : Admissible q X Z U δ) :
    √X ≤ Z := by
  have hp := h.qpos
  have hu := h.upper
  have hz := h.Zpos
  have he : 1 ≤ Z/q := (one_le_div hp).mpr h.below
  have hm : 1 ≤ U := by
    by_contra! hi
    have hh := Real.log_neg (by positivity : 0 < U/(Z/q))
      ((div_lt_one (by positivity)).mpr (hi.trans_le he))
    exact hh.not_ge ((mul_nonneg hd.le (Real.log_nonneg h.height_one)).trans h.wide)
  rw [Real.sqrt_le_iff]
  refine ⟨hz.le,?_⟩
  exact (le_mul_of_one_le_right h.Xpos.le (one_le_pow₀ hm (n := 2))).trans
    (h.cost.trans ((mul_le_mul_of_nonneg_right h.below hz.le).trans_eq (sq Z).symm))

theorem moving_limit (hΦ : Cutoff Φ 1) (he : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ {x Z : ℝ}, 0 ≤ x → √X ≤ Z →
      ‖(Z:ℂ)*pairingIntegral (moving x Z) Φ 1 - Z * pairingIntegral (fun _ => 1) Φ 1‖ ≤ η*Z := by
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_sqrt_atTop).eventually
      (eventually_ge_atTop (4*cutoffSize Φ/η))] with X hx h x Z hx' hz
  have hz' := (zero_lt_one.trans hx).trans_le hz
  have hy : 1 < x+Z := by linarith
  have hh : 4*cutoffSize Φ/η ≤ Real.log (x+Z) :=
    h.trans (Real.log_le_log (zero_lt_one.trans hx) (by linarith))
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz',mul_comm η]
  refine mul_le_mul_of_nonneg_left ((integral_close hx' hz' hy hΦ).trans ?_) hz'.le
  rw [div_mul_eq_mul_div,div_le_iff₀ (Real.log_pos hy)]
  exact (div_le_iff₀' he).mp hh

theorem moving_project (hΦ : Cutoff Φ 1) (hlim : ‖(Z * pairingIntegral (moving x Z) Φ 1) - Z * pairingIntegral (fun _ => 1) Φ 1‖ ≤ η*Z)
    (hm : ‖average q σ (fun χ => primeSum (moving x Z) x Z 1 χ *
      conj (testSum (band P₀ P) sharp Φ x Z χ)) -
        (bandMass (band P₀ P) : ℂ) * (Z * pairingIntegral (moving x Z) Φ 1)‖ ≤ 2*Z)
    (hc : CostAt q σ x Z P₀ P Φ) :
    Z * (bandMass (band P₀ P) * (energyOn 1 (fun _ => (1:ℂ)) - (energyOn 1 ((fun _ => 1) - ⇑Φ) + 2*η)) - 5) ≤
      mean q σ (fun χ => ‖primeSum (moving x Z) x Z 1 χ‖^2) := by
  let A := primeSum (moving x Z) x Z 1 (q := q)
  let B := testSum (band P₀ P) sharp Φ x Z (q := q)
  let M := bandMass (band P₀ P)
  have he : ‖average q σ (fun χ => A χ * conj (B χ)) - (M:ℂ) * (Z * pairingIntegral (fun _ => 1) Φ 1)‖ ≤
      2*Z + M*(η*Z) := by
    rw [← sub_add_sub_cancel _ ((M:ℂ) * (Z * pairingIntegral (moving x Z) Φ 1)) _]
    refine (norm_add_le _ _).trans (add_le_add hm ?_)
    have hn : 0 ≤ M := bandMass_nonneg _
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left hlim hn
  have hp := project (A := A) (B := B) zero_le_one one_bv hΦ he hc
  exact le_trans (le_of_eq (by unfold M; ring)) hp

theorem moving_parity (h : UniformTwists) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z U x : ℝ}, Grid x Z 1 (2*X) → Admissible q X Z U δ →
      q%4 ≠ 2 → ∀ σ, Z*(width q Z U - ε * Real.log X) ≤
        mean q σ (fun χ => ‖primeSum (moving x Z) x Z 1 χ‖^2) := by
  obtain ⟨L,hL,hgap,hw⟩ := choose_width hd he (energyOn_nonneg 1 (fun _ => 1))
  obtain ⟨Φ,hΦ,_,he'⟩ := approximate_cutoff zero_lt_one one_bv
    (show 0 < ε/16 by positivity)
  have hh : energyOn 1 ((fun _ => 1) - ⇑Φ) + 2*(ε/32) ≤ ε/8 := by linarith
  filter_upwards [hw,cost_translated (δ := δ) hL hΦ,uniform_main h le_rfl hΦ hL,
    moving_limit hΦ (show 0 < ε/32 by positivity),
    Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop 1)]
    with X hw hc hm hp hx q Z U x g ha h4 σ
  have hg := ha.gap hgap hw.1
  have hz := length_min hd ha
  have hy : 1 < x+Z := by linarith [g.start]
  obtain ⟨hf,hr⟩ := moving_control hy ha.Zpos
  have hb := hm hf (moving_le hy) hr g hg le_rfl h4 σ _ (Subset.refl _)
  have hl := moving_project hΦ (hp g.start hz) hb (hc g ha h4 σ)
  have hh' := mul_le_mul_of_nonneg_left (hw.2 ha _ hh) ha.Zpos.le
  rw [one_energy,one_mul] at hh'
  rw [one_energy] at hl
  exact hh'.trans hl

theorem moving_lifted (h : UniformTwists) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z U x : ℝ}, Grid x Z 1 (2*X) → Admissible q X Z U δ →
      Z*(width q Z U - ε * Real.log X) ≤ liftedMass q (primeSum (moving x Z) x Z 1) := by
  obtain ⟨γ,κ,hγ,hγ',hγE,hκ,hκ₁,hκ₂⟩ := transfer_powers hd he (show (0:ℝ) ≤ 1 by norm_num)
  filter_upwards [eventually_gt_atTop (1:ℝ),bounds_twice hκ,bounds_range hκ,
    (tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop (4:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2*1+4)/(ε/2))),
    moving_parity h (half_pos hd) (show 0 < ε/4 by positivity),
    Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop 1)]
    with X hx hb hb' hK hlog hi hs q Z U x g ha
  have ht := (div_le_iff₀ (by positivity)).mp hlog
  have hy : 1 < x+Z := by linarith [g.start,length_min hd ha]
  have hu : ∀ n ∈ interval x (1*Z), ‖sample (moving x Z) x Z n‖ ≤ X^κ :=
    fun n _ => (moving_le hy _).trans hK
  rw [← one_mul (width q Z U)]
  refine transfer_analytic hx ha hd he zero_le_one hγ hγ' hγE hκ₁ hκ₂ (by linarith)
    hb hb'.log g.within hu ?_
  intro d V hh h4 σ
  rw [one_mul]
  exact hi g hh h4 σ

end
end PrimeVariance.Unweighted
