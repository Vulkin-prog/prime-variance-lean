module

public import PrimeVariance.Plateau
public import PrimeVariance.OrdinaryPNT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform subset errors and real coefficient weights -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Fractional

open Mixed
open scoped Real Topology
variable {ι : Type*} {k q n : ℕ} {σ : Sign} {X Y H J P P₀ L C U Z K α δ ε η ρ a b c x y r : ℝ}
variable {f : ℝ → ℂ} {w W Φ : 𝓢(ℝ, ℂ)} {s t : Finset ℕ}

/-- Select exactly the negative errors. The choice may depend on all parameters. -/
theorem subset_lower {D u : ℕ → ℝ} (h : ∀ t ⊆ s, (∀ d ∈ t, u d ≠ 0) → -C ≤ ∑ d ∈ t, D d)
    (hu : ∀ d ∈ s, u d ∈ Set.Icc (0:ℝ) 1) :
    -C ≤ ∑ d ∈ s, u d * D d := by
  refine (h _ (filter_subset (fun d => D d < 0 ∧ u d ≠ 0) s) (fun d hd => (mem_filter.mp hd).2.2)).trans ?_
  rw [sum_filter]
  refine sum_le_sum fun d hd => ?_
  split
  · next hn => simpa using mul_le_mul_of_nonpos_right (hu d hd).2 hn.1.le
  · next hn =>
      by_cases h₀ : u d = 0
      · simp [h₀]
      exact mul_nonneg (hu d hd).1 (le_of_not_gt (fun he => hn ⟨he,h₀⟩))

def atom (q : ℕ) (σ : Sign) (X : ℝ) (A : DC q → ℂ) (Φ : 𝓢(ℝ, ℂ)) (d : ℕ) :=
  mean q σ fun χ => (A χ * conj (sharp d * Smooth.ramTwist Φ X d χ)).re

theorem weighted_eq (hx : 0 < X) (σ : Sign) (A : DC q → ℂ) (Φ : 𝓢(ℝ, ℂ))
    (s : Finset ℕ) (b : ℕ → ℂ) (u : ℕ → ℝ) (h : ∀ d ∈ s, b d = sharp d * ↑(u d)) :
    (average q σ (fun χ => A χ * conj (test s b Φ X χ))).re =
      ∑ d ∈ s, u d * atom q σ X A Φ d := by
  rw [average_re]
  simp only [mean,test_eq s b Φ hx,map_sum,mul_sum,Complex.re_sum,atom,mul_div_assoc',
    ← sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  refine sum_congr rfl fun χ _ => ?_
  rw [h d hd,show sharp d * ↑(u d) * Smooth.ramTwist Φ X d χ =
    (u d:ℂ) * (sharp d * Smooth.ramTwist Φ X d χ) by ring,
    map_mul,Complex.conj_ofReal,mul_left_comm]
  simp [Complex.mul_re]

theorem unweighted_eq (hx : 0 < X) (σ : Sign) (A : DC q → ℂ) (Φ : 𝓢(ℝ, ℂ))
    (s : Finset ℕ) :
    (average q σ (fun χ => A χ * conj (testSum s sharp Φ 0 X χ))).re =
      ∑ d ∈ s, atom q σ X A Φ d := by
  simpa only [testSum_zero,one_mul] using
    weighted_eq hx σ A Φ s sharp (fun _ => 1) (by simp)


theorem weighted_lower (hx : 0 < X) (A : DC q → ℂ) {z : ℂ}
    (b : ℕ → ℂ) (u : ℕ → ℝ)
    (h : ∀ t ⊆ s, (∀ d ∈ t, u d ≠ 0) → ‖average q σ (fun χ => A χ * conj (testSum t sharp Φ 0 X χ)) -
      (bandMass t : ℂ) * z‖ ≤ C)
    (hb : ∀ d ∈ s, b d = sharp d * ↑(u d))
    (hu : ∀ d ∈ s, u d ∈ Set.Icc (0:ℝ) 1) :
    (∑ d ∈ s, 1/(d.totient:ℝ) * u d) * z.re - C ≤
      (average q σ (fun χ => A χ * conj (test s b Φ X χ))).re := by
  let D (d : ℕ) := atom q σ X A Φ d - 1/(d.totient:ℝ) * z.re
  have he (t : Finset ℕ) (ht : t ⊆ s) (h₀ : ∀ d ∈ t, u d ≠ 0) : -C ≤ ∑ d ∈ t, D d := by
    have hl := (abs_le.mp ((Complex.abs_re_le_norm _).trans (h t ht h₀))).1
    rw [Complex.sub_re,unweighted_eq hx,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] at hl
    simpa only [D,sum_sub_distrib,← sum_mul,bandMass] using hl
  have hm := subset_lower he hu
  rw [weighted_eq hx σ A Φ s b u hb, sum_mul]
  simp only [D,mul_sub,sum_sub_distrib,mul_left_comm,mul_comm] at hm
  rw [show (∑ d ∈ s, 1/(d.totient:ℝ) * u d * z.re) =
    ∑ d ∈ s, u d * (1/(d.totient:ℝ) * z.re) by
      exact sum_congr rfl fun _ _ => by ring]
  rw [sub_eq_add_neg,add_comm]
  apply le_sub_iff_add_le.mp
  simpa only [mul_left_comm,mul_comm,mul_assoc] using hm


theorem Plateau.lower (hw : Plateau w η) (hh : 0 < H) (hy : 0 < Y)
    (hp : P₀ ≤ Y * Real.exp (η/2 * H)) (hn : (Gaussian.bandWeight H Y w n).re ≠ 0)
    (hn' : 0 < n) : P₀ ≤ n := by
  have he := (hw.inside _ (show Gaussian.bandWeight H Y w n ≠ 0 from
    fun h => hn (by rw [h,Complex.zero_re]))).1
  rw [lt_div_iff₀ hh] at he
  refine hp.trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul hy.ne' (Real.exp_pos _).ne',Real.log_exp]
  linarith

theorem plateau_pairing (ha : 0 < a)
    (hf : BoundedVariationOn f (Set.Icc 0 2)) (hΦ : Cutoff Φ 2) (hw : Plateau w η)
    (hρ : 0 < ρ) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {H : ℝ}, 0 < H → q % 4 ≠ 2 →
      X^ρ ≤ Real.exp (η/2 * H) →
      Gap q X X (X^ρ) (X/q * X^ρ) (Gaussian.edgeLength X q H) →
      ∀ σ : Sign,
      mass (band (X/q) (Gaussian.edgeLength X q H)) H (X/q) w * (X * ((pairingIntegral f Φ 2).re - a))
        - 2*X ≤ (average q σ (fun χ => primeSum f 0 X 2 χ *
          conj (Gaussian.smoothTest X H (Gaussian.edgeLength X q H) w Φ χ))).re := by
  filter_upwards [Vaughan.raw_on (by norm_num) le_rfl hf hΦ hρ,
    Vaughan.raw_limit (by norm_num) le_rfl hf Φ ha] with X he hl q H hh h4 ht g σ
  have hy := zero_lt_one.trans_le g.Yge
  have hp := mul_le_mul_of_nonneg_left ht hy.le
  let s := band (X/q) (Gaussian.edgeLength X q H)
  have he' := weighted_lower g.Xpos (primeSum f 0 X 2) (s := s) (σ := σ) (Φ := Φ)
    (z := Vaughan.raw f Φ X 2) (C := 2*X)
    (Gaussian.weight H (X/q) w) (fun d => (Gaussian.bandWeight H (X/q) w d).re)
    (fun t hts hu => he g le_rfl h4 σ t (by
      intro d hd
      have ha := ((mem_band (zero_le_one.trans g.Pge) d).mp (hts hd))
      exact (mem_band (zero_le_one.trans g.Pge) d).mpr
        ⟨⟨hw.lower hh hy hp (hu d hd) (Nat.pos_of_ne_zero ha.2.ne_zero),ha.1.2⟩,ha.2⟩))
    (fun d _ => congrArg (sharp d * ·) (hw.real _))
    (fun d _ => ⟨hw.nonneg _,hw.le_one _⟩)
  have hb := (abs_le.mp ((Complex.abs_re_le_norm _).trans hl)).1
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hb
  have hn : 0 ≤ mass s H (X/q) w := sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (hw.nonneg _)
  exact (sub_le_sub (mul_le_mul_of_nonneg_left
    (by linarith only [hb] : X*((pairingIntegral f Φ 2).re - a) ≤ (Vaughan.raw f Φ X 2).re) hn) le_rfl).trans he'


theorem plateau_for (x : ℝ) (ha : 0 < a) :
    ∃ (η : ℝ) (w : 𝓢(ℝ, ℂ)) (U : ℝ), Plateau w η ∧
      ∀ {Y H : ℝ}, 1 ≤ Y → 0 < H → U ≤ H →
      H*(x-2*a) ≤ mass (band Y (Y*Real.exp H)) H Y w * x - 2 := by
  obtain ⟨K,_,hk⟩ := mass_approx
  let η := min (a/(2*(|x|+1))) (1/3)
  have he : 0 < η := by unfold η; positivity
  obtain ⟨w,hw⟩ := plateau_exists he (min_le_right _ _)
  refine ⟨η,w,(K*|x|+2)/a,hw,?_⟩
  intro Y H hy hh hu
  have he' : η ≤ a/(2*(|x|+1)) := min_le_left _ _
  rw [le_div_iff₀ (by positivity)] at he'
  rw [div_le_iff₀ ha] at hu
  have hm := hk hw hy hh
  have hm' := mul_le_mul_of_nonneg_right hm (abs_nonneg x)
  rw [← abs_mul] at hm'
  linarith [(abs_le.mp hm').1,mul_le_mul_of_nonneg_right he' hh.le,mul_pos he hh]


theorem fractional_test (hk : 0 < k)
    (hf : BoundedVariationOn f (Set.Icc 0 2)) (ha : 0 < a) :
    ∃ (η U : ℝ), 0 < η ∧ η ≤ 1/3 ∧ ∀ {ρ C α : ℝ}, 0 < ρ → 0 < α →
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {H : ℝ}, 0 < H → U ≤ H →
      Gaussian.Admissible k q X H C α → X^ρ ≤ Real.exp (η/2 * H) →
      Gap q X X (X^ρ) (X/q * X^ρ) (Gaussian.edgeLength X q H) →
      ∀ σ : Sign, X*H*(energyOn 2 f - 6*a) ≤ (factorialRoot k * primeNorm k q σ X f)^2 := by
  obtain ⟨Φ,hΦ,_,he⟩ := approximate_cutoff (by norm_num : (0:ℝ) < 2) hf ha
  obtain ⟨η,w,U,hw,hm⟩ := plateau_for ((pairingIntegral f Φ 2).re - a/2)
    (show 0 < 3*a/4 by positivity)
  refine ⟨η,U,hw.pos,hw.small,?_⟩
  intro ρ C α hρ hα
  filter_upwards [plateau_pairing (half_pos ha) hf hΦ hw hρ, large_range hρ,
    smooth_upper hk C hα ha hw.cutoff hw.energy hΦ] with X hb hl hc q H hh hu hq ht hg σ
  have hx := hg.Xpos
  have hz := hg.q_large
  have hp := (hl hz hg.below hq.parity σ).pos
  have ho := overlap (by norm_num : (0:ℝ) ≤ 2) hf hΦ
  have hm' := mul_le_mul_of_nonneg_left (hm hg.Yge hh hu) hx.le
  have hp' := hb hh hq.parity ht hg σ
  have h₀ := Smooth.energy_nonneg Φ
  have hs := holder_bound hk hp (primeSum f 0 X 2) _
    (show 0 ≤ X*H*(Smooth.energy Φ+a) by positivity) (hc hx hh hq σ)
  unfold primeNorm
  unfold Gaussian.edgeLength at hp' hs
  linarith only [hs,hp',hm',mul_le_mul_of_nonneg_left he (mul_nonneg hx.le hh.le),
    congrArg (fun z : ℝ => X*H*z) ho]

end Fractional

end
end PrimeVariance
