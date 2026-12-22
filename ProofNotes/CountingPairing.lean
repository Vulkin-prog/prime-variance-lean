module

public import ProofNotes.CountingWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mixed moment and its projection for a moving weight

The uniform finite stage uses only the variation bound. The diagonal is
evaluated for the limiting weight 1, so that a single smooth cutoff works
for all sufficiently large X. -/

open Finset Filter ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Mixed Vaughan

variable {X P₀ P U δ ε η H R L B t : ℝ} {q n : ℕ} {σ : Sign}
variable {Φ : 𝓢(ℝ, ℂ)}

open Smooth Exc Translate

/-- Reuse the finite data from the constant function. -/
theorem clipped_pairing (hΦ : Cutoff Φ 2) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {H P₀ P : ℝ}, Gap q X X H P₀ P →
      ∀ {R : ℝ}, 1 ≤ R → R^16 ≤ H →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P (X^ε) → ∀ σ : Sign,
      ‖(∑ χ ∈ family q σ, primeSum (clipped X) 0 X 1 χ * conj (testSum I b Φ 0 X χ)) -
        (family q σ).card * diagonal (clipped X) 0 X 1 I b Φ‖ ≤ q * X * ((X^ε)^32/R) := by
  have hw : Cutoff (conjugate Φ) 2 := fun t ht => hΦ t (fun h => ht (by simp [h]))
  filter_upwards [stages le_rfl (by norm_num) one_bv hw he,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop variationCap)]
    with X h hx hv q H P₀ P g R hr hu I b hi σ
  obtain ⟨A,h⟩ := h
  obtain ⟨hf,hrf⟩ := clipped_control hx
  have hh : Stage X A (X^ε) 1 (clipped X) (conjugate Φ) :=
    ⟨h.control,h.allowance,h.length,h.upper,hf,hrf.trans hv,h.cutoff,h.shifts,h.size⟩
  rw [error_eq,interval_start]
  exact (hh.finite g hr hu hi.conjugate σ).trans (finite_cost g hr hu hh.allowance.large)

theorem clipped_band (hΦ : Cutoff Φ 1) (hL : 0 < L) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {H P₀ P : ℝ}, Gap q X X H P₀ P →
      X^L ≤ H → q%4 ≠ 2 → ∀ σ : Sign, ∀ I ⊆ band P₀ P,
      ‖average q σ (fun χ => primeSum (clipped X) 0 X 1 χ * conj (testSum I sharp Φ 0 X χ)) -
        (bandMass I : ℂ) * Vaughan.raw (clipped X) Φ X 1‖ ≤ 2*X := by
  let δ := L/560
  have hd : 0 < δ := by unfold δ; positivity
  have hΦ' : Cutoff Φ 2 := fun t ht => ⟨(hΦ _ ht).1,(hΦ _ ht).2.trans (by norm_num)⟩
  filter_upwards [clipped_pairing hΦ' hd,bounds_twice hd,large_range hd,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (4*cutoffSize Φ)),
    eventually_gt_atTop (1:ℝ)] with X he hk hm hr hx q H P₀ P g ha h4 σ I hI
  have hx' := g.Xpos
  have h₁ := hm g.q_large g.below h4 σ
  have hs₀ := g.sharp hk
  have hs : Support I sharp P₀ P (X^δ) :=
    ⟨fun l hl => hs₀.sqfree l (hI hl), fun l hl => hs₀.lower l (hI hl),
      fun l hl => hs₀.upper l (hI hl), fun l hl => hs₀.coeff l (hI hl)⟩
  have hh : ((X^δ)^35)^16 ≤ H := by
    rw [← pow_mul,← Real.rpow_mul_natCast hx'.le,show δ*(↑(35*16:ℕ) : ℝ) = L by unfold δ; norm_num]
    exact ha
  have hg : Grid 0 X 1 (2*X) :=
    ⟨le_rfl,hx.le,by norm_num,by norm_num,by linarith,by linarith⟩
  have ht := he g (one_le_pow₀ hk.one) hh hs σ
  rw [← sub_add_sub_cancel _ (diagonal (clipped X) 0 X 1 I sharp Φ) _,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact h₁.normalize hk.pos.le hx'.le (pow_pos hk.pos 35) (by positivity)
      (by rw [← pow_add]) _ _ ht
  · rw [diagonal_eq]
    refine (arithmetic_signal hk hg.within (zero_le_one.trans g.Pge) g.upper
      hs.within hs.sqfree ?_).trans (raw_error g hk.two hh)
    exact fun n _ => (sample_product hx Φ n).trans hr

theorem clipped_project (hΦ : Cutoff Φ 1) (hlim : ‖Vaughan.raw (clipped X) Φ X 1 - X * pairingIntegral (fun _ => 1) Φ 1‖ ≤ η*X)
    (hm : ‖average q σ (fun χ => primeSum (clipped X) 0 X 1 χ *
      conj (testSum (band P₀ P) sharp Φ 0 X χ)) -
        (bandMass (band P₀ P) : ℂ) * Vaughan.raw (clipped X) Φ X 1‖ ≤ 2*X)
    (hc : CostAt q σ 0 X P₀ P Φ) :
    X * (bandMass (band P₀ P) * (energyOn 1 (fun _ => (1:ℂ)) - (energyOn 1 ((fun _ => 1) - ⇑Φ) + 2*η)) - 5) ≤
      mean q σ (fun χ => ‖primeSum (clipped X) 0 X 1 χ‖^2) := by
  let A := primeSum (clipped X) 0 X 1 (q := q)
  let B := testSum (band P₀ P) sharp Φ 0 X (q := q)
  let M := bandMass (band P₀ P)
  have he : ‖average q σ (fun χ => A χ * conj (B χ)) - (M:ℂ) * (X * pairingIntegral (fun _ => 1) Φ 1)‖ ≤
      2*X + M*(η*X) := by
    rw [← sub_add_sub_cancel _ ((M:ℂ) * Vaughan.raw (clipped X) Φ X 1) _]
    refine (norm_add_le _ _).trans (add_le_add hm ?_)
    have hn : 0 ≤ M := bandMass_nonneg _
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left hlim hn
  have hp := project (A := A) (B := B) zero_le_one one_bv hΦ he hc
  exact le_trans (le_of_eq (by unfold M; ring)) hp

theorem clipped_lower (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {U : ℝ}, Admissible q X X U δ → q%4 ≠ 2 → ∀ σ,
      X*(energyOn 1 (fun _ => (1:ℂ))*width q X U - ε * Real.log X) ≤
        mean q σ (fun χ => ‖primeSum (clipped X) 0 X 1 χ‖^2) := by
  obtain ⟨L,hL,hgap,hw⟩ := choose_width hd he (energyOn_nonneg 1 (fun _ => 1))
  obtain ⟨Φ,hΦ,_,he'⟩ := approximate_cutoff zero_lt_one one_bv
    (show 0 < ε/16 by positivity)
  have hh : energyOn 1 ((fun _ => 1) - ⇑Φ) + 2*(ε/32) ≤ ε/8 := by linarith
  filter_upwards [hw,cost_initial (δ := δ) hL hΦ,clipped_band hΦ hL,
    clipped_limit Φ (show 0 < ε/32 by positivity)]
    with X hw hc hm hp q U g h4 σ
  have hg := g.gap hgap hw.1
  have ha := hm hg le_rfl h4 σ _ (Subset.refl _)
  exact (mul_le_mul_of_nonneg_left (hw.2 g _ hh) g.Xpos.le).trans
    (clipped_project hΦ hp ha (hc g h4 σ))

/-- Large induced conductors give the nonprincipal estimate at all moduli. -/
theorem clipped_lifted (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {U : ℝ}, Admissible q X X U δ →
      X*(width q X U - ε * Real.log X) ≤ liftedMass q (primeSum (clipped X) 0 X 1) := by
  obtain ⟨γ,κ,hγ,hγ',hγE,hκ,hκ₁,hκ₂⟩ := transfer_powers hd he (show (0:ℝ) ≤ 1 by norm_num)
  filter_upwards [eventually_gt_atTop (1:ℝ),bounds_twice hκ,bounds_range hκ,
    (tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop (4:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2*1+4)/(ε/2))),
    clipped_lower (half_pos hd) (show 0 < ε/4 by positivity)]
    with X hx hb hb' hK hlog hi q U ha
  have ht := (div_le_iff₀ (by positivity)).mp hlog
  have g : Grid 0 X 1 (2*X) := ⟨le_rfl,hx.le,by norm_num,by norm_num,by linarith,by linarith⟩
  have hu : ∀ n ∈ interval 0 (1*X), ‖sample (clipped X) 0 X n‖ ≤ X^κ :=
    fun n _ => (clipped_le hx _).trans hK
  rw [← one_mul (width q X U)]
  refine transfer_analytic hx ha hd he zero_le_one hγ hγ' hγE hκ₁ hκ₂ (by linarith)
    hb hb'.log g.within hu ?_
  intro d V h h4 σ
  have h₀ := hi h h4 σ
  rw [one_energy] at h₀
  exact h₀

end
end PrimeVariance.Unweighted
