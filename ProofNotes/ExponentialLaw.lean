module

public import ProofNotes.MomentMethod
public import PrimeVariance.MomentLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exponential limit in the example following Proposition 12.3 -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Gaussian
@[expose] public section

open Law
variable {X H L V a b : ℝ} {w Φ : 𝓢(ℝ, ℂ)} {k q : ℕ} {σ : Sign}
  {x h : ℕ → ℝ} {Q : ℕ → ℕ} {π : ℕ → Sign} {α C : ℝ}

/-- The nonnegative variable chosen in the paper. -/
def statistic (X H : ℝ) (w Φ : 𝓢(ℝ, ℂ)) (χ : DC q) :=
  ‖smoothTest X H (edgeLength X q H) w Φ χ‖^2 /
    (X*H*(Smooth.energy w * Smooth.energy Φ))

def distribution (q : ℕ) (σ : Sign) (X H : ℝ) (w Φ : 𝓢(ℝ, ℂ)) :=
  empirical (family q σ) (statistic X H w Φ)

theorem moment_distribution (hf : 0 < (family q σ).card) (k : ℕ)
    (X H : ℝ) (w Φ : 𝓢(ℝ, ℂ)) :
    moment (distribution q σ X H w Φ) k =
      normalizedMoment k q σ X H w Φ / (Smooth.energy w * Smooth.energy Φ)^k := by
  rw [distribution,moment,empirical_integral hf]
  simp only [statistic,div_pow,← pow_mul,mul_pow,normalizedMoment,mean]
  simp_rw [← Finset.sum_div]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem limit_moment (hx : Tendsto x atTop atTop)
    (had : ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop, Admissible k (Q i) (x i) (h i) C α)
    (ha : 0 < α) (hw : Mixed.Cutoff w 1) (hΦ : Mixed.Cutoff Φ 2)
    (hc : 0 < Smooth.energy w * Smooth.energy Φ) (π : ℕ → Sign) (k : ℕ) :
    Tendsto (fun i => moment (distribution (Q i) (π i) (x i) (h i) w Φ) k)
      atTop (𝓝 (k.factorial:ℝ)) := by
  obtain ⟨_,hq,_⟩ := scale_limits (k:=1) (by decide) ha hx (had 1 (by decide))
  have hf : ∀ᶠ i in atTop, 0 < (family (Q i) (π i)).card := by
    filter_upwards [hq.eventually eventually_family_lower, had 1 (by decide)]
      with i hf hi using (hf hi.parity (π i)).1
  rcases Nat.eq_zero_or_pos k with hk|hk
  · subst k
    simp [moment]
  have hl : Tendsto (fun i => normalizedMoment k (Q i) (π i) (x i) (h i) w Φ)
      atTop (𝓝 (gaussianMass k w Φ)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    filter_upwards [hx.eventually (proposition_12_3 hk C ha hw hΦ hε),had k hk] with i hi hi'
    rw [Real.dist_eq]
    exact hi _ _ hi' _
  have ht := hl.div_const ((Smooth.energy w * Smooth.energy Φ)^k)
  rw [gaussianMass,mul_div_cancel_right₀ _ (pow_ne_zero k hc.ne')] at ht
  apply ht.congr'
  filter_upwards [hf] with i hi
  exact (moment_distribution hi k _ _ _ _).symm

theorem limit_distribution (hx : Tendsto x atTop atTop)
    (had : ∀ k : ℕ, 0 < k → ∀ᶠ i in atTop, Admissible k (Q i) (x i) (h i) C α)
    (ha : 0 < α) (hw : Mixed.Cutoff w 1) (hΦ : Mixed.Cutoff Φ 2)
    (hc : 0 < Smooth.energy w * Smooth.energy Φ) (π : ℕ → Sign) :
    Tendsto (fun i => distribution (Q i) (π i) (x i) (h i) w Φ)
      atTop (𝓝 exponential) := by
  have hm := limit_moment hx had ha hw hΦ hc π
  refine FactorialLimit.tendsto ⟨fun _ => empirical_all _ _,hm,?_⟩
  intro k
  obtain ⟨hh,hq,_⟩ := scale_limits (k:=1) (by decide) ha hx (had 1 (by decide))
  apply (hm k).congr'
  filter_upwards [hq.eventually eventually_family_lower,had 1 (by decide),
    hx.eventually (eventually_gt_atTop 0),hh.eventually (eventually_gt_atTop 0)]
    with i hf hi hi' hH
  exact (empirical_absolute (f := statistic (x i) (h i) w Φ) (hf hi.parity (π i)).1
    (fun _ _ => by unfold statistic; positivity) k).symm

/-- The example in §12, with the factor 1 inside the second parenthesis. -/
def exampleWidth (X : ℝ) (q : ℕ) :=
  Real.sqrt (Real.log X * (1 + Real.log (X/q)))

theorem width_bounds (hL : 1 ≤ L) (hv : 0 ≤ V) (hv' : V ≤ L)
    (hs : 1 + V ≤ (1 / (8 * ((k:ℝ) + 1)))^2 * L) :
    L^(1/4:ℝ) ≤ Real.sqrt (L*(1+V)) ∧ V ≤ Real.sqrt (L*(1+V)) ∧
    (k:ℝ)*(V + 2*Real.sqrt (L*(1+V))) ≤ L - V + (-(1/4:ℝ))*L := by
  have hl : 0 < L := by linarith
  have hvh : V ≤ Real.sqrt (L*(1+V)) :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_mul hv' (by linarith) hv hl.le)
  refine ⟨?_, hvh, ?_⟩
  · have hs' : L ≤ L*(1+V) := le_mul_of_one_le_right hl.le (by linarith)
    refine le_trans ?_ (Real.sqrt_le_sqrt hs')
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  · have hh : Real.sqrt (L*(1+V)) ≤ L / (8*((k:ℝ)+1)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      refine (mul_le_mul_of_nonneg_left hs hl.le).trans_eq ?_
      rw [div_pow,div_pow]; ring
    have hh' := (le_div_iff₀ (by positivity)).mp hh
    linarith [mul_le_mul_of_nonneg_left hvh (Nat.cast_nonneg k)]

theorem width_admissible (hx : 0 < X) (hl : 1 ≤ Real.log X) (hq : 0 < q)
    (hp : q % 4 ≠ 2) (hu : (q:ℝ) ≤ X)
    (hs : 1 + Real.log (X/q) ≤ (1 / (8 * ((k:ℝ) + 1)))^2 * Real.log X) :
    Admissible k q X (exampleWidth X q) 1 (1/4) := by
  have hqr : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq' : 0 < (q:ℝ) := by positivity
  have hv := Real.log_nonneg ((le_div_iff₀ hq').mpr (by simpa using hu))
  have hd := Real.log_div hx.ne' hq'.ne'
  obtain ⟨h₁,h₂,h₃⟩ := width_bounds hl hv (by linarith [Real.log_nonneg hqr]) hs
  refine ⟨hq,hp,hu,h₁,by rw [one_mul]; exact h₂,?_⟩
  have he : 0 < edgeLength X q (exampleWidth X q) := by unfold edgeLength; positivity
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow, Real.log_div (by positivity) (by positivity),
    Real.log_pow, edgeLength, Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul hq'.ne' (by positivity), Real.log_rpow hx]
  push_cast
  unfold exampleWidth
  have hf : Real.log (q:ℝ) = Real.log X - Real.log (X/q) := by linarith
  rw [hf]
  linarith

theorem eventually_width_admissible (hx : Tendsto x atTop atTop)
    (hq : ∀ᶠ i in atTop, 0 < Q i ∧ Q i % 4 ≠ 2 ∧ (Q i:ℝ) ≤ x i)
    (hlim : Tendsto (fun i => Real.log (Q i) / Real.log (x i)) atTop (𝓝 1)) (k : ℕ) :
    ∀ᶠ i in atTop, Admissible k (Q i) (x i) (exampleWidth (x i) (Q i)) 1 (1/4) := by
  have hl := Real.tendsto_log_atTop.comp hx
  have hz : Tendsto (fun i => (Real.log (x i))⁻¹ + (1 - Real.log (Q i) / Real.log (x i)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using hl.inv_tendsto_atTop.add
      ((tendsto_const_nhds (x:=(1:ℝ))).sub hlim)
  have he : 0 < (1 / (8 * ((k:ℝ) + 1)))^2 := by positivity
  filter_upwards [hz.eventually (gt_mem_nhds he), hq, hx.eventually (eventually_gt_atTop 0),
    hl.eventually (eventually_ge_atTop 1)] with i hi hq' hp hL
  obtain ⟨hq₁,hq₂,hq₃⟩ := hq'
  change 1 ≤ Real.log (x i) at hL
  have hL' : 0 < Real.log (x i) := by linarith
  apply width_admissible hp hL hq₁ hq₂ hq₃
  apply (div_le_iff₀ hL').mp
  refine le_trans (le_of_eq ?_) hi.le
  rw [Real.log_div hp.ne' (by positivity)]
  field_simp

theorem positive_energy (hw : w ≠ 0) : 0 < Smooth.energy w := by
  obtain ⟨a,ha⟩ : ∃ a : ℝ, w a ≠ 0 := by
    by_contra! h
    exact hw (by ext a : 1; exact h a)
  exact integral_pos_of_integrable_nonneg_ne_zero (x:=a) (w.continuous.norm.pow 2)
    (Smooth.integrable_sq w) (fun _ => sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))

/-- Weak convergence for every sequence in the near-diagonal example.
The parity may be chosen afresh at each index. -/
theorem exponential_example (hx : Tendsto x atTop atTop)
    (hq : ∀ᶠ i in atTop, 0 < Q i ∧ Q i % 4 ≠ 2 ∧ (Q i:ℝ) ≤ x i)
    (hlim : Tendsto (fun i => Real.log (Q i) / Real.log (x i)) atTop (𝓝 1))
    (hw : Mixed.Cutoff w 1) (hΦ : Mixed.Cutoff Φ 2)
    (hw₀ : w ≠ 0) (hΦ₀ : Φ ≠ 0) (π : ℕ → Sign) :
    Tendsto (fun i => distribution (Q i) (π i) (x i) (exampleWidth (x i) (Q i)) w Φ)
      atTop (𝓝 exponential) :=
  limit_distribution (C:=1) (α:=1/4) hx (fun k _ => eventually_width_admissible hx hq hlim k)
    (by norm_num) hw hΦ (mul_pos (positive_energy hw₀) (positive_energy hΦ₀)) π

end
end PrimeVariance.Gaussian

#print axioms PrimeVariance.Gaussian.exponential_example
