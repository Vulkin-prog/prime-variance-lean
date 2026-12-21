module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The method of moments for the exponential law of rate one -/

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal ComplexConjugate Nat
noncomputable section
namespace PrimeVariance.Law
@[expose] public section

variable {μ : ProbabilityMeasure ℝ} {ν : ℕ → ProbabilityMeasure ℝ}
  {a x t δ ε : ℝ} {k n : ℕ}

def moment (μ : ProbabilityMeasure ℝ) (k : ℕ) : ℝ :=
  ∫ x : ℝ, x^k ∂(μ : Measure ℝ)

def absolute (μ : ProbabilityMeasure ℝ) (k : ℕ) : ℝ :=
  ∫ x : ℝ, ‖x‖^k ∂(μ : Measure ℝ)

def AllMoments (μ : ProbabilityMeasure ℝ) := ∀ k : ℕ, MemLp id k (μ : Measure ℝ)

theorem allMoments_of_nonzero (h : ∀ k : ℕ, absolute μ k ≠ 0) : AllMoments μ := by
  intro k
  by_cases hk : k = 0
  · subst k
    simp
    fun_prop
  rw [← integrable_norm_rpow_iff (by fun_prop) (by exact_mod_cast hk) (by simp)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast, id_eq]
  by_contra hn
  exact h k (integral_undef hn)

def exponential : ProbabilityMeasure ℝ :=
  ⟨expMeasure 1,isProbabilityMeasure_expMeasure zero_lt_one⟩

theorem integral_exp {f : ℝ → ℝ} (hf : ∀ x > 0, f x = x^k) :
    ∫ x, f x ∂(exponential : Measure ℝ) = (k.factorial:ℝ) := by
  change ∫ x, f x ∂(volume.withDensity (exponentialPDF 1)) = _
  have hm : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top),
    ← Real.Gamma_nat_eq_factorial,Real.Gamma_eq_integral (by positivity),
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 from volume.ae_ne _] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · simp [Set.indicator_of_notMem,exponentialPDF_of_neg h,not_lt.mpr h.le]
  · simp [exponentialPDF_of_nonneg h.le,ENNReal.toReal_ofReal (Real.exp_pos _).le,
      h,hf _ h,mul_comm]

theorem moment_exp (k : ℕ) : moment exponential k = (k.factorial : ℝ) :=
  integral_exp (fun _ _ => rfl)

theorem absolute_exp (k : ℕ) : absolute exponential k = (k.factorial : ℝ) :=
  integral_exp (fun _ h => by rw [Real.norm_eq_abs,abs_of_pos h])

theorem exp_all : AllMoments exponential := by
  apply allMoments_of_nonzero
  intro k
  rw [absolute_exp]
  exact_mod_cast Nat.factorial_ne_zero k

def jet (μ : ProbabilityMeasure ℝ) (k : ℕ) := iteratedDeriv k (charFun (μ:Measure ℝ))

theorem jet_zero (h : AllMoments μ) (k : ℕ) :
    jet μ k 0 = Complex.I^k * (moment μ k : ℂ) := by
  rw [jet,iteratedDeriv_charFun_zero (h k)]
  simp [moment,← integral_complex_ofReal]

theorem jet_bound (h : AllMoments μ) (k : ℕ) (x : ℝ) :
    ‖jet μ k x‖ ≤ absolute μ k := by
  rw [jet,iteratedDeriv_charFun (h k),norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul]
  apply (norm_integral_le_integral_norm _).trans_eq
  simp [absolute,Complex.norm_exp_mul_I]

theorem jet_smooth (h : AllMoments μ) (k n : ℕ) : ContDiff ℝ n (jet μ k) := by
  induction k generalizing n with
  | zero => simpa [jet] using contDiff_charFun (h n)
  | succ k ih =>
    have hh := ih (n+1)
    rw [Nat.cast_add,Nat.cast_one] at hh
    exact (by rw [jet,iteratedDeriv_succ]; exact hh.deriv')

theorem jet_iterate (μ : ProbabilityMeasure ℝ) (k n : ℕ) :
    iteratedDeriv n (jet μ k) = jet μ (k+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Nat.add_succ]
    unfold jet
    rw [iteratedDeriv_succ]

def partialJet (μ : ProbabilityMeasure ℝ) (k n : ℕ) (a t : ℝ) :=
  ∑ j ∈ Finset.range (n+1), ((j.factorial:ℝ)⁻¹ * t^j) • (jet μ (k+j) a)

/-- We need the bound only on a short interval, uniformly in its origin. -/
theorem partial_bound (h : AllMoments μ) (k n : ℕ) (a : ℝ) (ht : 0 < t) :
    ‖jet μ k (a+t) - partialJet μ k n a t‖ ≤
      absolute μ (n+(k+1)) * t^(n+1) / n.factorial := by
  have ha : a < a+t := by linarith
  have uniq := uniqueDiffOn_Icc ha
  have eq (j : ℕ) (y : ℝ) (hy : y ∈ Set.Icc a (a+t)) :
      iteratedDerivWithin j (jet μ k) (Set.Icc a (a+t)) y = jet μ (k+j) y := by
    rw [iteratedDerivWithin_eq_iteratedDeriv uniq (jet_smooth h k j).contDiffAt hy,jet_iterate]
  have hp : ContDiff ℝ ((n : WithTop ℕ∞)+1) (jet μ k) := by
    simpa using jet_smooth h k (n+1)
  have he := taylor_mean_remainder_bound hp.contDiffOn
    (Set.right_mem_Icc.mpr ha.le)
    (C := absolute μ (n+(k+1))) (fun y hy => by
      rw [eq _ _ hy, show k+(n+1) = n+(k+1) by omega]
      exact jet_bound h _ _)
  rw [taylor_within_apply,add_sub_cancel_left] at he
  simp_rw [eq _ a (Set.left_mem_Icc.mpr ha.le)] at he
  exact he

theorem factorial_ratio (k n : ℕ) (ht : 0 < t) (ht' : t ≤ 1) :
    ((n+(k+1)).factorial:ℝ) * t^(n+1) / n.factorial ≤
      (2^(k+1) * ((k+1).factorial:ℝ)) * (2*t)^n := by
  have hfn : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hc : ((n+(k+1)).factorial:ℝ) ≤
      2^(n+(k+1)) * (n.factorial:ℝ) * ((k+1).factorial:ℝ) := by
    exact_mod_cast (show (n+(k+1)).factorial ≤
      2^(n+(k+1)) * n.factorial * (k+1).factorial by
      rw [← Nat.add_choose_mul_factorial_mul_factorial n (k+1)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)))
  rw [div_le_iff₀ hfn]
  calc
    _ ≤ 2^(n+(k+1)) * (n.factorial:ℝ) * ((k+1).factorial:ℝ) * t^n :=
      mul_le_mul hc (pow_le_pow_of_le_one ht.le ht' (Nat.le_succ n)) (by positivity)
        (by positivity)
    _ = _ := by rw [pow_add,mul_pow]; ring

structure FactorialLimit (ν : ℕ → ProbabilityMeasure ℝ) : Prop where
  integrable : ∀ i, AllMoments (ν i)
  raw : ∀ k : ℕ, Tendsto (fun i => moment (ν i) k) atTop (𝓝 (k.factorial:ℝ))
  norm : ∀ k : ℕ, Tendsto (fun i => absolute (ν i) k) atTop (𝓝 (k.factorial:ℝ))

def JetLimit (ν : ℕ → ProbabilityMeasure ℝ) (t : ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (fun i => jet (ν i) k t) atTop (𝓝 (jet exponential k t))

theorem FactorialLimit.at_zero (h : FactorialLimit ν) : JetLimit ν 0 := by
  intro k
  simp_rw [fun i => jet_zero (h.integrable i) k, jet_zero exp_all k,moment_exp]
  exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (h.raw k))

theorem JetLimit.partial (h : JetLimit ν a) (k n : ℕ) (t : ℝ) :
    Tendsto (fun i => partialJet (ν i) k n a t) atTop
      (𝓝 (partialJet exponential k n a t)) := by
  unfold partialJet
  exact tendsto_finsetSum _ fun j _ => (h (k+j)).const_smul _

theorem FactorialLimit.step (h : FactorialLimit ν) (ha : JetLimit ν a)
    (ht : 0 < t) (ht' : 2*t < 1) : JetLimit ν (a+t) := by
  intro k
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have he : 0 < ε/3 := by positivity
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ht').const_mul
    (2^(k+1) * ((k+1).factorial:ℝ))
  rw [mul_zero] at hu
  obtain ⟨n,hn⟩ := (hu.eventually (gt_mem_nhds he)).exists
  have hr := (factorial_ratio k n ht (by linarith)).trans_lt hn
  have hz : dist (jet exponential k (a+t)) (partialJet exponential k n a t) < ε/3 := by
    rw [dist_eq_norm]
    have hb := partial_bound exp_all k n a ht
    rw [absolute_exp] at hb
    exact hb.trans_lt hr
  have hlim := ((h.norm (n+(k+1))).mul_const (t^(n+1))).div_const (n.factorial:ℝ)
  filter_upwards [hlim.eventually (gt_mem_nhds hr),
    (Metric.tendsto_nhds.mp (ha.partial k n t)) _ he] with i hi hi'
  have hv : dist (jet (ν i) k (a+t)) (partialJet (ν i) k n a t) < ε/3 := by
    rw [dist_eq_norm]
    exact (partial_bound (h.integrable i) k n a ht).trans_lt hi
  apply (dist_triangle _ (partialJet (ν i) k n a t) _).trans_lt
  apply lt_of_le_of_lt (add_le_add_right
    (dist_triangle _ (partialJet exponential k n a t) _) _)
  rw [dist_comm (partialJet exponential k n a t)]
  linarith only [hv,hi',hz]

theorem FactorialLimit.positive (h : FactorialLimit ν) (ht : 0 < t) : JetLimit ν t := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*t)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have hs : 0 < t/n := by positivity
  have hs' : 2*(t/n) < 1 := by rw [← mul_div_assoc,div_lt_iff₀ hn',one_mul]; exact hn
  have hr (m : ℕ) : JetLimit ν (m*(t/n)) := by
    induction m with
    | zero => simpa using h.at_zero
    | succ m ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact h.step ih hs hs'
  simpa only [mul_div_cancel₀ _ hn'.ne'] using hr n

/-- Weak convergence follows from the raw and absolute moments converging
to k! for every k. For nonnegative laws these two sequences agree. -/
theorem FactorialLimit.tendsto (h : FactorialLimit ν) :
    Tendsto ν atTop (𝓝 exponential) := by
  have aux (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun i => charFun (ν i : Measure ℝ) t) atTop
        (𝓝 (charFun (exponential : Measure ℝ) t)) := by
    have hh : JetLimit ν t := by
      rcases ht.eq_or_lt with h'|h'
      · exact h' ▸ h.at_zero
      · exact h.positive h'
    simpa [jet] using hh 0
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  rcases le_total 0 t with ht|ht
  · exact aux t ht
  · simpa only [charFun_neg, map_star, starRingEnd_apply, star_star] using
      (aux (-t) (neg_nonneg.mpr ht)).conj

variable {ι : Type*} {s : Finset ι} {f : ι → ℝ}

/-- The distribution of f on a uniformly sampled finite set. The mass
at zero for an empty set is unused once the parity families are nonempty. -/
def empiricalRaw (s : Finset ι) (f : ι → ℝ) : Measure ℝ :=
  if 0 < s.card then
    (s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, Measure.dirac (f i)
  else Measure.dirac 0

def empirical (s : Finset ι) (f : ι → ℝ) : ProbabilityMeasure ℝ :=
  ⟨empiricalRaw s f, by
    constructor
    unfold empiricalRaw
    split
    next hs =>
      have hh : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hs.ne'
      simp only [smul_apply,sum_apply,measure_univ,sum_const,nsmul_eq_mul,mul_one,smul_eq_mul]
      exact ENNReal.inv_mul_cancel hh (by simp)
    next => exact measure_univ⟩

theorem empirical_eq (s : Finset ι) (f : ι → ℝ) :
    (empirical s f : Measure ℝ) = empiricalRaw s f := rfl

theorem empirical_all (s : Finset ι) (f : ι → ℝ) : AllMoments (empirical s f) := by
  intro k
  by_cases hk : k = 0
  · subst k
    simp
    fun_prop
  rw [← integrable_norm_rpow_iff (by fun_prop) (by exact_mod_cast hk) (by simp)]
  by_cases hs : 0 < s.card
  · simp only [empirical_eq,empiricalRaw,ite_eq_left hs]
    apply Integrable.smul_measure
    · exact integrable_finsetSum_measure.mpr (fun _ _ => integrable_dirac (by simp))
    · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast hs.ne')
  · simp only [empirical_eq,empiricalRaw,ite_eq_right hs]
    exact integrable_dirac (by simp)

theorem empirical_integral (hs : 0 < s.card) (f : ι → ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(empirical s f : Measure ℝ) = (∑ i ∈ s, g (f i)) / s.card := by
  simp only [empirical_eq,empiricalRaw,ite_eq_left hs]
  change ∫ x, g x ∂((s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, Measure.dirac (f i)) = _
  rw [integral_smul_measure,integral_finsetSum_measure (μ := fun i => Measure.dirac (f i))
    (s := s) (f := g) (fun _ _ => integrable_dirac (by simp)),
    ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,div_eq_inv_mul]
  simp_rw [integral_dirac]

theorem empirical_absolute (hs : 0 < s.card) (hf : ∀ i ∈ s, 0 ≤ f i) (k : ℕ) :
    absolute (empirical s f) k = moment (empirical s f) k := by
  rw [absolute,moment,empirical_integral hs,empirical_integral hs]
  congr 1
  exact sum_congr rfl fun i hi => by rw [Real.norm_eq_abs,abs_of_nonneg (hf i hi)]

end
end PrimeVariance.Law
