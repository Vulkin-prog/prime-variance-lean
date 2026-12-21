module

public import PrimeVariance.MomentRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Passage from the model to the complete smooth moment -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}
variable {σ τ : Equiv.Perm (Fin k)}
variable {ι : Type*} {δ : ℝ} {a₁ a₂ b₁ b₂ z t : ℂ}
variable {m : ℕ} [NeZero m] {V : Box k} {i₀ j₀ : Fin k}
variable {S : Finset Nat.Primes} {α ε : ℝ}
variable {d j e f l r₀ : ℕ} {P J : ℝ} {p₀ : Nat.Primes} {Z : ℕ → ℂ}
variable {s T : Finset ℕ} {a₀ : ℕ} {χ : DC q} {sign : Sign}
variable {𝓕₀ : Filter ι} {h x : ι → ℝ} {Q : ι → ℕ}

theorem scale_limits (hk : 0 < k) (hα : 0 < α) (hx : Tendsto x 𝓕₀ atTop)
    (hu : ∀ᶠ i in 𝓕₀, Admissible k (Q i) (x i) (h i) C α) :
    Tendsto h 𝓕₀ atTop ∧ Tendsto Q 𝓕₀ atTop ∧
      ∀ᶠ i in 𝓕₀, MomentRange k (Q i) (x i) (h i) C α := by
  have he := Real.tendsto_log_atTop.comp hx
  have ht := tendsto_atTop_mono' 𝓕₀ (f₂ := h) (hu.mono fun _ hi => hi.lower)
    ((tendsto_rpow_atTop hα).comp he)
  have hr : ∀ᶠ i in 𝓕₀, MomentRange k (Q i) (x i) (h i) C α := by
    filter_upwards [hu,he.eventually (eventually_ge_atTop 1),ht.eventually (eventually_ge_atTop 2)]
      with i hi hil hih using ⟨hi,hk,hα,hil,hih⟩
  refine ⟨ht,tendsto_natCast_atTop_iff (R := ℝ) |>.mp ?_,hr⟩
  exact tendsto_atTop_mono' 𝓕₀ (hr.mono fun _ hi => hi.conductor) ((tendsto_rpow_atTop hα).comp hx)

theorem modelAt_limit [𝓕₀.IsCountablyGenerated] (hw : Mixed.Cutoff w 1)
    (hΦ : Mixed.Cutoff Φ 2) (hx : Tendsto x 𝓕₀ atTop) (hh : Tendsto h 𝓕₀ atTop)
    (hr : ∀ᶠ i in 𝓕₀, MomentRange k (Q i) (x i) (h i) C α) (σ : Sign) :
    Tendsto (fun i => modelAt k (Q i) (x i) (h i) w (Smooth.G σ Φ) / (h i)^k)
      𝓕₀ (𝓝 (gaussianMass k w Φ)) := by
  have hn : Tendsto (fun i => ⌈x i⌉₊) 𝓕₀ atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    exact tendsto_atTop_mono (fun _ => Nat.le_ceil _) hx
  have he : ∀ᶠ i in 𝓕₀, ModelData k (order k ⌈x i⌉₊) (Q i) ⌈x i⌉₊ (primesFor k ⌈x i⌉₊ (h i))
      (x i) (h i) (Real.log (x i/Q i)) C α := by
    filter_upwards [hr,hn.eventually (eventually_ge_atTop 2)] with i hi hi' using hi.model hi'
  have hu := model_limit (compact_of_cutoff hw)
    (fun t ht => by by_contra ht'; exact not_lt.mpr ht (hw t ht').1)
    (Φ := Φ) (fun t ht => by by_contra ht'; exact not_lt.mpr ht (hΦ t ht').1) hh hn he σ
  have hcast : Tendsto (fun i => ((modelAt k (Q i) (x i) (h i) w (Smooth.G σ Φ) /
      (h i)^k:ℝ):ℂ)) 𝓕₀ (𝓝 (gaussianMass k w Φ : ℂ)) := by
    simp only [modelAt,randomMoment,Complex.ofReal_div,averageMoment_cast,Complex.ofReal_pow]
    exact hu
  simpa only [Function.comp_def,Complex.ofReal_re] using
    (Complex.continuous_re.tendsto _).comp hcast

theorem cost_limit (hk : 0 < k) (hα : 0 < α) (hx : Tendsto x 𝓕₀ atTop)
    (hh : Tendsto h 𝓕₀ atTop) (w W : 𝓢(ℝ, ℂ)) :
    ∃ r : ℕ, Tendsto (fun i => cost w W k r (x i) (gain (x i) α k) / (h i)^k) 𝓕₀ (𝓝 0) := by
  obtain ⟨r,hr⟩ := choose_cost hk hα
  have hs : ∀ᶠ i in 𝓕₀, 1 ≤ x i ∧ 1 ≤ h i :=
    (hx.eventually (eventually_ge_atTop 1)).and (hh.eventually (eventually_ge_atTop 1))
  have hc (i : ι) (hi : 1 ≤ x i) : 0 ≤ cost w W k r (x i) (gain (x i) α k) := by
    have := zero_lt_one.trans_le hi
    have := powerCost_nonneg w W k r
    unfold cost gain
    positivity
  refine ⟨r,squeeze_zero' ?_ ?_ (tendsto_const_nhds.div_atTop (a := powerCost w W k r) hx)⟩
  · filter_upwards [hs] with i hi using div_nonneg (hc i hi.1)
      (pow_nonneg (zero_le_one.trans hi.2) _)
  · filter_upwards [hs] with i hi using (div_le_self (hc i hi.1) (one_le_pow₀ hi.2)).trans
      (hr hi.1 w W)

theorem whole_limit [𝓕₀.IsCountablyGenerated] (hk : 0 < k) (hα : 0 < α)
    (hw : Mixed.Cutoff w 1) (hΦ : Mixed.Cutoff Φ 2) (hx : Tendsto x 𝓕₀ atTop)
    (hu : ∀ᶠ i in 𝓕₀, Admissible k (Q i) (x i) (h i) C α) (σ : Sign) :
    Tendsto (fun i => fullMoment k (Q i) σ (h i) (x i/Q i) (edgeLength (x i) (Q i) (h i))
      w (Smooth.G σ Φ) / (h i)^k) 𝓕₀ (𝓝 (gaussianMass k w Φ)) := by
  obtain ⟨hh,hq,hr⟩ := scale_limits hk hα hx hu
  have hm := modelAt_limit hw hΦ hx hh hr σ
  obtain ⟨r,he⟩ := cost_limit hk hα hx hh w (Smooth.G σ Φ)
  have ha := (tendsto_rpow_neg_atTop (by linarith : 0 < α/3)).comp hx
  have ht := (he.const_mul 2).add (ha.mul (hm.add he))
  rw [mul_zero,zero_mul,add_zero] at ht
  apply tendsto_of_tendsto_of_dist hm
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ ht
  filter_upwards [hr,hq.eventually (estimates_eventually (by linarith : 0 < α/3))]
    with i hi hq'
  have hhi := hi.divisors.height
  rw [Real.dist_eq,abs_sub_comm,← sub_div,abs_div,abs_of_pos (pow_pos hhi k)]
  apply (div_le_div_of_nonneg_right (hi.transfer (hq' hi.parity σ) hw (Smooth.G σ Φ) r)
    (pow_nonneg hhi.le k)).trans_eq
  simp only [Function.comp_apply,add_div,mul_div_assoc]



def normalizedMoment (k q : ℕ) (σ : Sign) (X H : ℝ) (w Φ : 𝓢(ℝ, ℂ)) :=
  mean q σ (fun χ => ‖smoothTest X H (edgeLength X q H) w Φ χ‖^(2*k)) / (X*H)^k

theorem smooth_limit [𝓕₀.IsCountablyGenerated] (hk : 0 < k) (hα : 0 < α)
    (hw : Mixed.Cutoff w 1) (hΦ : Mixed.Cutoff Φ 2) (hx : Tendsto x 𝓕₀ atTop)
    (hu : ∀ᶠ i in 𝓕₀, Admissible k (Q i) (x i) (h i) C α) (σ : Sign) :
    Tendsto (fun i => normalizedMoment k (Q i) σ (x i) (h i) w Φ)
      𝓕₀ (𝓝 (gaussianMass k w Φ)) := by
  obtain ⟨_,hq,hr⟩ := scale_limits hk hα hx hu
  apply (whole_limit hk hα hw hΦ hx hu σ).congr'
  filter_upwards [hr,hq.eventually (eventually_gt_atTop 1)] with i hi hi'
  have : NeZero (Q i) := ⟨hi.positive.ne'⟩
  rw [normalizedMoment,mean_test hi.xpos hi'.ne',mul_pow,mul_div_mul_left _ _
    (pow_ne_zero k hi.xpos.ne')]
  rfl

/-- Uniform in the conductor, the width and both primitive parities.
This is the even moment in Proposition 12.3, divided by (X H)^k. -/
theorem proposition_12_3 (hk : 0 < k) (C : ℝ) (hα : 0 < α)
    (hw : Mixed.Cutoff w 1) (hΦ : Mixed.Cutoff Φ 2) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) (H : ℝ), Admissible k q X H C α → ∀ σ : Sign,
      |normalizedMoment k q σ X H w Φ - gaussianMass k w Φ| < ε := by
  let I := {p : ℝ × ℕ × ℝ // Admissible k p.2.1 p.1 p.2.2 C α}
  let x (p : I) := p.val.1
  let Q (p : I) := p.val.2.1
  let h (p : I) := p.val.2.2
  let l := comap x atTop
  have hx : Tendsto x l atTop := tendsto_comap
  have hu : ∀ᶠ p in l, Admissible k (Q p) (x p) (h p) C α :=
    Eventually.of_forall (fun p => p.property)
  have he : ∀ᶠ p in l, ∀ σ : Sign, |normalizedMoment k (Q p) σ (x p) (h p) w Φ -
      gaussianMass k w Φ| < ε := by
    apply eventually_all.mpr
    intro σ
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (smooth_limit hk hα hw hΦ hx hu σ) ε hε)
  filter_upwards [eventually_comap.mp he] with X hX q H hr
  exact hX ⟨(X,q,H),hr⟩ rfl

end Gaussian

end
end PrimeVariance
