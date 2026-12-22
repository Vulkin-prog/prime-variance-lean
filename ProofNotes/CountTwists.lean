module

public import ProofNotes.CountExceptions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A sharper exceptional set for ordinary prime counts via UniformTwists -/

open Finset Filter ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Mixed Vaughan

open Mixed.Exc
variable {θ κ ν δ ε η c : ℝ} {Φ : 𝓢(ℝ,ℂ)}

theorem gate_inputs (h : UniformTwists) (hΦ : Cutoff Φ 2) (hk : 0 < κ) :
    ∀ᶠ X : ℝ in atTop, Inputs X (X^κ) (gate X) Φ := by
  obtain ⟨C,hC⟩ := smooth_size Φ
  have ht := tendsto_rpow_atTop hk
  filter_upwards [bounds_twice hk,h κ hk, ht.eventually (eventually_ge_atTop variationCap),
    ht.eventually (eventually_ge_atTop (cutoffSize Φ)),
    ht.eventually (eventually_ge_atTop (4*variationCap*C)),eventually_gt_atTop 1]
    with X hc hp hr hs he hx
  obtain ⟨hf,hf'⟩ := gate_control hx
  refine ⟨hc,hp,hf,hf'.trans hr,hΦ,hs,C,hC,?_⟩
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf' (by norm_num : (0:ℝ) ≤ 4)) hC.nn).trans he

theorem gate_twisted (h : UniformTwists)
    (hΦ : Cutoff Φ 2) (ht : 0 < θ) (hn : 0 < ν) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ X : ℝ in atTop, ∀ {δ Q P : ℝ}, θ ≤ δ → Scales X Q P δ →
      ∀ {P₀ : ℝ}, X/Q * X^θ ≤ P₀ → P₀ ≤ P →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P (X^κ) →
      ∃ E : Finset ℕ, Count E X Q P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → ∀ σ,
          ‖(∑ χ ∈ family q σ, primeSum (gate X) 0 X 2 χ * conj (test I b Φ X χ)) -
            (family q σ).card * diagonal (gate X) 0 X 2 I b Φ‖ ≤ q*(X/X^κ) := by
  let κ := min (θ/16) (ν/40)
  have hk : 0 < κ := by unfold κ; positivity
  have hk₁ : κ*16 ≤ θ := (le_div_iff₀ (by norm_num : (0:ℝ) < 16)).mp (min_le_left _ _)
  have hk₂ : κ*40 ≤ ν := (le_div_iff₀ (by norm_num : (0:ℝ) < 40)).mp (min_le_right _ _)
  have hw : Cutoff (Smooth.conjugate Φ) 2 := fun t h' =>
    hΦ t (fun h'' => h' (by simp [h'']))
  refine ⟨κ,hk,?_⟩
  filter_upwards [gate_inputs h hw hk,
    (tendsto_rpow_atTop hk).eventually (eventually_ge_atTop 64)]
    with X hi hx δ Q P hd s P₀ hb hc I b hI
  obtain ⟨E,he,hq⟩ := finite_tail hi hI (s.regime hd hk₁ hx hb hc)
  refine ⟨E,s.count (he.trans ?_),hq⟩
  rw [← Real.rpow_mul_natCast s.Xpos.le,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le s.height hk₂)
    (zero_le_one.trans (signalScale_one s.Qpos _))

theorem twisted_average (h : UniformTwists)
    (hΦ : Cutoff Φ 2) (ht : 0 < θ) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {δ Q P : ℝ}, θ ≤ δ → Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, Count E X Q P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → q % 4 ≠ 2 → ∀ σ,
          ‖average q σ (fun χ => primeSum (clipped X) 0 X 1 χ *
            conj (testSum (band (X/Q*X^θ) P) sharp Φ 0 X χ)) -
            (bandMass (band (X/Q*X^θ) P) : ℂ) * Vaughan.raw (clipped X) Φ X 1‖ ≤ 2*X := by
  obtain ⟨κ,hk,ha⟩ := gate_twisted h hΦ ht hn
  filter_upwards [ha,gated_signal Φ,
    large_range (show 0 < κ/4 by positivity),bounds_range hk]
    with X hr hs hl hb δ Q P hd s
  have hx := s.Xpos
  have hp := zero_le_one.trans s.Pone
  have hP : P ≤ √X :=
    (le_mul_of_one_le_right hp (Real.one_le_rpow s.height s.margin.le)).trans s.cap
  obtain ⟨E,he,hE⟩ := hr hd s le_rfl (s.ordered hd)
    (Support.bandSharp hb hp (s.P_le_Q.trans s.stop))
  refine ⟨E,he,?_⟩
  intro q hQ hu ho h4 σ
  have hm := hl (s.sqrt.trans hQ) hu h4 σ
  have hu' : (X^(κ/4))^3 * 1 ≤ X^κ := by
    rw [mul_one,← Real.rpow_mul_natCast hx.le]
    apply Real.rpow_le_rpow_of_exponent_le s.height
    push_cast
    linarith
  let T := diagonal (clipped X) 0 X 1 (band (X/Q*X^θ) P) sharp Φ
  rw [← sub_add_sub_cancel _ T _,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hs hp hP))
  simp only [testSum_zero]
  apply hm.normalize (by positivity) hx.le (by positivity) (by norm_num) hu'
  rw [mul_assoc, ← mul_div_assoc, mul_one]
  simpa only [gate_prime hx,gate_diagonal hx] using hE hQ hu ho σ

/-- An exceptional set valid for both primitive parity families. -/
theorem twisted_primitive (h : UniformTwists) (hd : 0 < δ) (he : 0 < ε) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, Count E X Q P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → q % 4 ≠ 2 → ∀ σ,
          X*(1 * Real.log (P*Q/X) - ε*Real.log X) ≤
            mean q σ (fun χ => ‖primeSum (clipped X) 0 X 1 χ‖^2) := by
  obtain ⟨θ,ht,htd,hw⟩ := Exc.choose hd he zero_le_one
  obtain ⟨Φ,hΦ,_,he'⟩ := approximate_cutoff zero_lt_one one_bv
    (show 0 < ε/16 by positivity)
  have hc : Cutoff Φ 2 := fun t h => ⟨(hΦ _ h).1,(hΦ _ h).2.trans (by norm_num)⟩
  have hh : energyOn 1 ((fun _ => 1) - ⇑Φ) + 2*(ε/32) ≤ ε/8 := by linarith
  filter_upwards [hw,twisted_average h hc ht hn,Exc.cost hc ht,
    clipped_limit Φ (show 0 < ε/32 by positivity)]
    with X hw hm hb hp Q P s
  obtain ⟨E,hE,hm'⟩ := hm htd s
  refine ⟨E,hE,?_⟩
  intro q hq hu ho h4 σ
  have h := clipped_project hΦ hp (hm' hq hu ho h4 σ) (hb htd s hq hu h4 σ)
  rw [one_energy] at h
  exact (mul_le_mul_of_nonneg_left (hw s _ hh) s.Xpos.le).trans h

theorem twisted_strong (h : UniformTwists) (hd : 0 < δ) (he : 0 < ε) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, Count E X Q P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          Strong q (primeSum (clipped X) 0 X 1) (X*((1:ℝ) * Real.log (P*Q/X) - ε*Real.log X)) := by
  have hA : (0:ℝ) ≤ 1 := zero_le_one
  obtain ⟨γ,κ,_,hhl,hha,hκ,hκ₁,hκ₂⟩ := transfer_powers (lt_min hd hn) he hA
  have hg : 0 < γ := by linarith
  have hl : 2*γ ≤ δ := by linarith [le_min_iff.mp hhl |>.1]
  have hi : ν/3 + 2*γ ≤ ν := by linarith [le_min_iff.mp hhl |>.2]
  have ha : γ * (1:ℝ) ≤ ε/4 := by linarith [mul_nonneg hg.le hA]
  filter_upwards [eventually_gt_atTop (1:ℝ),bounds_twice hκ,bounds_range hκ,
    (tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop (4:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2*(1:ℝ) + 4)/(ε/2))),
    twisted_primitive h (half_pos hd) (show 0 < ε/4 by positivity)
      (show 0 < ν/3 by positivity)]
    with X hx hb hb' hK hlog hp Q P s
  obtain ⟨D,hD,hm⟩ := hp (s.descend hg.le hl)
  refine ⟨badMultiples D (X^γ),s.loss hg.le hi hD,?_⟩
  have g : Grid 0 X 1 (2*X) := ⟨le_rfl,hx.le,by norm_num,by norm_num,by linarith,by linarith⟩
  have ht := (div_le_iff₀ (by positivity)).mp hlog
  intro q hq hu ho
  exact transfer_at s hx he hA hg hl ha hκ₁ (by linarith) (by linarith) hb hb'.log
    g.within (a := sample (clipped X) 0 X) (fun _ _ => (clipped_le hx _).trans hK) hm hq hu ho

theorem twisted_three (h : UniformTwists) (hd : 0 < δ) (he : 0 < ε) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, Count E X Q P ν ∧
        ∀ {q : ℕ} [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          triple q X (Real.log (P*Q/X)-ε*Real.log X) := by
  filter_upwards [Exc.weighted h unitCut_bv hd (half_pos he) (half_pos hn),
    twisted_strong h hd (half_pos he) (half_pos hn),move_to_counts he,
    (tendsto_rpow_atTop (half_pos hn)).eventually (eventually_ge_atTop 2)]
    with X h₁ h₂ hm hx Q P s
  obtain ⟨D,hD,hd'⟩ := h₁ s
  obtain ⟨E,hE,he'⟩ := h₂ s
  refine ⟨D ∪ E,Count.union s hx hD hE,?_⟩
  intro q hq₀ hq hu ho
  have ho' := not_or.mp (mt mem_union.mpr ho)
  have ht := hd' hq hu ho'.1
  have eq : (primeSum unitCut 0 X 2 (q := q)) = A X := funext (unitCut_prime s.Xpos)
  rw [unitCut_energy,one_mul,eq] at ht
  have hc := he' hq hu ho'.2
  rw [one_mul] at hc
  exact hm s.log_le ht hc

/-- The prescribed coefficient in the count version of Corollary 1.4.
Both log-weighted sums get the same c on their own scale. -/
theorem twisted_prescribed (h : UniformTwists) (hh : 0 ≤ η) (hc : 0 < c) (hs : η+c < 1/6) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ) ≤ X^(3*η+2*c+ν) ∧
      ∀ {q : ℕ} [NeZero q], X^(2/3-η) ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
        c * X / Real.log X ≤ countVariance q X ∧ triple q X (c*Real.log X) := by
  obtain ⟨δ,hd,hg,hd'⟩ := Tradeoff.choose hs hn
  filter_upwards [twisted_three h hd hd hd,eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 2)] with X h hx hu'
  obtain ⟨E,hE,hq⟩ := h (Tradeoff.scales hx.le hh hc hd hg)
  refine ⟨E,Tradeoff.strong_count hx hh hc hd hd' hu' hE,?_⟩
  intro q hq₀ hl hu ho
  have ht := hq hl hu ho
  have hp := zero_lt_one.trans hx
  have heq : Real.log (X^(1/3+(η+c)+δ)*X^(2/3-η)/X) - δ*Real.log X = c*Real.log X := by
    apply mul_left_cancel₀ hp.ne'
    rw [Tradeoff.width hp]
    ring
  rw [heq] at ht
  have he := ht.2.2.1
  rw [mul_div_cancel_right₀ _ (Real.log_pos hx).ne',mul_comm,← mul_div_assoc] at he
  exact ⟨he,ht⟩

/-- Arbitrarily few exceptions in the sense of an arbitrarily small
positive exponent. The same η and c work for classes and both parities. -/
theorem twisted_near (h : UniformTwists) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ) ≤ X^ξ ∧
      ∀ {q : ℕ} [NeZero q], X^(2/3-η) ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
        c * X / Real.log X ≤ countVariance q X ∧ triple q X (c*Real.log X) := by
  let η := min (ξ/6) (1/18)
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 1/18 := min_le_right _ _
  have he'' : η ≤ ξ/6 := min_le_left _ _
  refine ⟨η,η,he,he,?_⟩
  filter_upwards [twisted_prescribed h he.le he (by linarith) he,
    eventually_ge_atTop (1:ℝ)] with X hh hx
  obtain ⟨E,hE,hq⟩ := hh
  exact ⟨E,hE.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith)),hq⟩

end
end PrimeVariance.Unweighted
