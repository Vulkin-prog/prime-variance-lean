module

public import ProofNotes.PrimeNumbers
public import PrimeVariance.DirectVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A prime count on the longer ambient interval for the second sieve

The extra cutoff at one makes the weight on [0,2] vanish on (1,2].
Its variation stays bounded when the endpoint X changes. -/

open Finset Filter ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Mixed Vaughan

variable {X δ ε : ℝ} {q : ℕ}
variable {Φ : 𝓢(ℝ, ℂ)}

open Mixed.Exc Translate Sift
variable {θ ν : ℝ}

def truncated (X t : ℝ) : ℝ := if t ≤ 1 then ratio X (t*X) else 0

def gate (X t : ℝ) : ℂ := truncated X t

theorem gate_range (hx : 1 < X) (t : ℝ) : truncated X t ∈ Set.Icc (0:ℝ) 4 := by
  unfold truncated
  split
  · exact ⟨(ratio_pos hx _).le,ratio_upper hx _⟩
  · exact ⟨le_rfl,by norm_num⟩

theorem gate_le (hx : 1 < X) (t : ℝ) : ‖gate X t‖ ≤ 4 := by
  rw [gate,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gate_range hx t).1]
  exact (gate_range hx t).2

theorem gate_control (hx : 1 < X) :
    BoundedVariationOn (gate X) (Set.Icc 0 2) ∧ Mixed.radius (gate X) 2 ≤ variationCap := by
  have h : AntitoneOn (truncated X) (Set.Icc 0 2) := by
    intro x _ y _ hxy
    by_cases hy : y ≤ 1
    · simp only [truncated,ite_eq_left hy,ite_eq_left (hxy.trans hy)]
      exact ratio_anti hx (mul_le_mul_of_nonneg_right hxy (zero_lt_one.trans hx).le)
    · rw [show truncated X y = 0 from ite_eq_right hy]
      exact (gate_range hx _).1
  have he : eVariationOn (gate X) (Set.Icc 0 2) ≤ eVariationOn Complex.ofReal (Set.Icc 0 4) :=
    eVariationOn.comp_le_of_antitoneOn Complex.ofReal _ h fun t _ => gate_range hx t
  have hf : BoundedVariationOn Complex.ofReal (Set.Icc 0 4) := by
    simpa only [Set.univ_inter] using
      Complex.isometry_ofReal.lipschitzWith.locallyBoundedVariationOn Set.univ 0 4
        (Set.mem_univ _) (Set.mem_univ _)
  exact ⟨ne_top_of_le_ne_top hf he,add_le_add (gate_le hx _) (ENNReal.toReal_mono hf he)⟩

theorem sampled_gate (hx : 0 < X) (n : ℕ) :
    sample (gate X) 0 X n =
      if (n:ℝ) ≤ X then sample (clipped X) 0 X n else 0 := by
  simp only [sample,sub_zero,gate,truncated,clipped,div_le_iff₀ hx,one_mul]
  split <;> simp

theorem truncate_sum (hx : 0 < X) (g : ℕ → ℂ) :
    ∑ n ∈ interval 0 (2*X), mangoldtWeight (sample (gate X) 0 X) n * g n =
    ∑ n ∈ interval 0 (1*X), mangoldtWeight (sample (clipped X) 0 X) n * g n := by
  have h₁ : initial X ⊆ initial (2*X) :=
    Icc_subset_Icc le_rfl (Nat.floor_mono (by linarith : X ≤ 2*X))
  rw [interval_start,interval_start,one_mul]
  rw [← sum_subset h₁ (f := fun n => mangoldtWeight (sample (gate X) 0 X) n * g n) ?_]
  · exact sum_congr rfl fun n hn => by
      rw [mangoldtWeight,sampled_gate hx,ite_eq_left (((in_initial hx.le n).mp hn).2)]
      rfl
  · intro n hn ho
    have hu : ¬ (n:ℝ) ≤ X := fun hh =>
      ho ((in_initial hx.le n).mpr ⟨((in_initial (by positivity) n).mp hn).1,hh⟩)
    simp only [mangoldtWeight,sampled_gate hx,ite_eq_right hu,mul_zero,zero_mul]

theorem gate_prime (hx : 0 < X) (χ : DC q) :
    primeSum (gate X) 0 X 2 χ = primeSum (clipped X) 0 X 1 χ :=
  truncate_sum hx (fun n => χ n)

theorem gate_diagonal (hx : 0 < X) (I : Finset ℕ) (b : ℕ → ℂ) (Φ : 𝓢(ℝ,ℂ)) :
    diagonal (gate X) 0 X 2 I b Φ = diagonal (clipped X) 0 X 1 I b Φ :=
  truncate_sum hx (fun n => conj (testAt I b Φ 0 X n))

theorem gate_raw (hΦ : Cutoff Φ 2) (ht : 0 < θ) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {δ Q P : ℝ}, θ ≤ δ → Exc.Scales X Q P δ →
      ∀ {P₀ : ℝ}, X/Q * X^θ ≤ P₀ → P₀ ≤ P →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P (X^saving θ ν) →
      ∃ E : Finset ℕ, DirectCount E X P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → ∀ σ,
          ‖(∑ χ ∈ family q σ, primeSum (gate X) 0 X 2 χ * conj (test I b Φ X χ)) -
            (family q σ).card * diagonal (gate X) 0 X 2 I b Φ‖ ≤ q*(X/X^saving θ ν) := by
  have hk := saving_pos ht hn
  have hw : Cutoff (Smooth.conjugate Φ) 2 := fun t h' =>
    hΦ t (fun h'' => h' (by simp [h'']))
  obtain ⟨C,hC⟩ := smooth_size (Smooth.conjugate Φ)
  have he := tendsto_rpow_atTop hk
  filter_upwards [stages (by norm_num) le_rfl unitCut_bv hw hk,bounds_twice_sixteen hk,
    he.eventually (eventually_ge_atTop (4*variationCap*C)),
    he.eventually (eventually_ge_atTop variationCap),
    he.eventually (eventually_ge_atTop 128),eventually_ge_atTop 2]
    with X h hb hr hv hx hX δ Q P hd s P₀ h₁ h₂ I b hi
  obtain ⟨A,hA⟩ := h
  have hx' : 1 < X := by linarith
  obtain ⟨hf,hrf⟩ := gate_control hx'
  have ha : Stage X A (X^saving θ ν) 2 (gate X) (Smooth.conjugate Φ) :=
    ⟨hA.control,hA.allowance,hA.length,hA.upper,hf,hrf.trans hv,hA.cutoff,hA.shifts,hA.size⟩
  have hc : 4*Mixed.radius (gate X) 2*C ≤ X^saving θ ν :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrf (by norm_num : (0:ℝ) ≤ 4))
      hC.nn).trans hr
  have hp := zero_le_one.trans s.Pone
  have hP : P ≤ √X :=
    (le_mul_of_one_le_right hp (Real.one_le_rpow s.height s.margin.le)).trans s.cap
  have hu : P^2 ≤ 2*X := (pow_le_pow_left₀ hp hP 2).trans (by rw [Real.sq_sqrt s.Xpos.le]; linarith)
  obtain ⟨W,hW,hw'⟩ := optimal hX hx hb hA.control s.Pone hu
  have ob : Setup X P₀ P Q A (X^saving θ ν) W I (fun i => conj (b i)) (gate X) (Smooth.conjugate Φ) :=
    ⟨ha,⟨C,hC,hc⟩,hx,dyadic_regime s hd hx h₁ h₂,hi.conjugate,hW⟩
  obtain ⟨E,hE,hq⟩ := Sift.finite_tail ob
  exact ⟨E,save_count s.height s.Pone hx hw' hE,hq⟩

theorem gated_signal (Φ : 𝓢(ℝ, ℂ)) : ∀ᶠ X : ℝ in atTop, ∀ {P₀ P : ℝ}, 0 ≤ P → P ≤ √X →
      ‖diagonal (clipped X) 0 X 1 (band P₀ P) sharp Φ -
        (bandMass (band P₀ P) : ℂ) * Vaughan.raw (clipped X) Φ X 1‖ ≤ X := by
  let L : ℝ := 1/2/2/15
  have hk : 0 < L := by unfold L; norm_num
  filter_upwards [bounds_twice hk,power_gap (by norm_num : (0:ℝ) < 1/2),
    (tendsto_rpow_atTop hk).eventually (eventually_ge_atTop (4*cutoffSize Φ)),
    eventually_gt_atTop (1:ℝ)] with X hb he hr hx P₀ P hp hP
  have hx' := zero_lt_one.trans hx
  have hh : P ≤ 2*X := hP.trans ((Real.sqrt_le_iff.mpr ⟨hx'.le,by nlinarith⟩).trans (by linarith))
  have hi : Support (band P₀ P) sharp P₀ P (X^L) := Support.bandSharp hb hp hh
  have hs : 10*(X^L)^3 ≤ √X := by
    rw [Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_right he.1 (by positivity : 0 ≤ (X^L)^3)).trans
      ((mul_comm _ _).le.trans he.2)
  have hg : Grid 0 X 1 (2*X) := ⟨le_rfl,hx.le,by norm_num,by norm_num,by linarith,by linarith⟩
  rw [diagonal_eq]
  refine (arithmetic_signal hb hg.within hp hh hi.within hi.sqfree
    (fun n _ => (sample_product hx Φ n).trans hr)).trans ?_
  simpa only [zero_mul,add_zero] using
    scale_cost hx.le hb.one hP hs hb.pos.le (le_refl 0) hb.pos.le

theorem gated_average
    (hΦ : Cutoff Φ 2) (ht : 0 < θ) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {δ Q P : ℝ}, θ ≤ δ → Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, DirectCount E X P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → q % 4 ≠ 2 → ∀ σ,
          ‖average q σ (fun χ => primeSum (clipped X) 0 X 1 χ *
            conj (testSum (band (X/Q*X^θ) P) sharp Φ 0 X χ)) -
            (bandMass (band (X/Q*X^θ) P) : ℂ) * Vaughan.raw (clipped X) Φ X 1‖ ≤ 2*X := by
  have hk := saving_pos ht hn
  filter_upwards [gate_raw hΦ ht hn,gated_signal Φ,
    large_range (show 0 < saving θ ν/4 by positivity),bounds_range hk]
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
  have hu' : (X^(saving θ ν/4))^3 * 1 ≤ X^saving θ ν := by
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
theorem gated_primitive (hd : 0 < δ) (he : 0 < ε) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, DirectCount E X P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → q % 4 ≠ 2 → ∀ σ,
          X*(1 * Real.log (P*Q/X) - ε*Real.log X) ≤
            mean q σ (fun χ => ‖primeSum (clipped X) 0 X 1 χ‖^2) := by
  obtain ⟨θ,ht,htd,hw⟩ := Exc.choose hd he zero_le_one
  obtain ⟨Φ,hΦ,_,he'⟩ := approximate_cutoff zero_lt_one one_bv
    (show 0 < ε/16 by positivity)
  have hc : Cutoff Φ 2 := fun t h => ⟨(hΦ _ h).1,(hΦ _ h).2.trans (by norm_num)⟩
  have hh : energyOn 1 ((fun _ => 1) - ⇑Φ) + 2*(ε/32) ≤ ε/8 := by linarith
  filter_upwards [hw,gated_average hc ht hn,Exc.cost hc ht,
    clipped_limit Φ (show 0 < ε/32 by positivity)]
    with X hw hm hb hp Q P s
  obtain ⟨E,hE,hm'⟩ := hm htd s
  refine ⟨E,hE,?_⟩
  intro q hq hu ho h4 σ
  have h := clipped_project hΦ hp (hm' hq hu ho h4 σ) (hb htd s hq hu h4 σ)
  rw [one_energy] at h
  exact (mul_le_mul_of_nonneg_left (hw s _ hh) s.Xpos.le).trans h

theorem gated_strong (hd : 0 < δ) (he : 0 < ε) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, DirectCount E X P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          Strong q (primeSum (clipped X) 0 X 1) (X*((1:ℝ) * Real.log (P*Q/X) - ε*Real.log X)) := by
  have hA : (0:ℝ) ≤ 1 := zero_le_one
  obtain ⟨γ,κ,_,hhl,hha,hκ,hκ₁,hκ₂⟩ := transfer_powers (lt_min hd hn) he hA
  have hg : 0 < γ := by linarith
  have hl : 2*γ ≤ δ := by linarith [le_min_iff.mp hhl |>.1]
  have hi : ν/3 + γ ≤ ν := by linarith [le_min_iff.mp hhl |>.2]
  have ha : γ * (1:ℝ) ≤ ε/4 := by linarith [mul_nonneg hg.le hA]
  filter_upwards [eventually_gt_atTop (1:ℝ),bounds_twice hκ,bounds_range hκ,
    (tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop (4:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2*(1:ℝ) + 4)/(ε/2))),
    gated_primitive (half_pos hd) (show 0 < ε/4 by positivity)
      (show 0 < ν/3 by positivity)]
    with X hx hb hb' hK hlog hp Q P s
  obtain ⟨D,hD,hm⟩ := hp (s.descend hg.le hl)
  refine ⟨badMultiples D (X^γ),hD.multiples hx.le s.Pone hi,?_⟩
  have g : Grid 0 X 1 (2*X) := ⟨le_rfl,hx.le,by norm_num,by norm_num,by linarith,by linarith⟩
  have ht := (div_le_iff₀ (by positivity)).mp hlog
  intro q hq hu ho
  exact transfer_at s hx he hA hg hl ha hκ₁ (by linarith) (by linarith) hb hb'.log
    g.within (a := sample (clipped X) 0 X) (fun _ _ => (clipped_le hx _).trans hK) hm hq hu ho

end
end PrimeVariance.Unweighted
