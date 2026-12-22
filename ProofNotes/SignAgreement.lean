module

public import ProofNotes.SignEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Agreement of all admissible prime weights in mean square -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.AtOne
@[expose] public section

open Mixed Fractional Unweighted
variable {q d k n : ℕ} {σ : Sign} {X Y K H T R L C M D E b c a u v t y Z ρ η δ ε κ : ℝ}
variable {f : ℝ → ℂ}

open Endpoints Pairs
variable {x B : ℝ} {S : Finset ℕ} {m : ℕ} {w : ℕ → ℝ} {z : ℕ → ℂ}

variable {F : Finset (DC q)} {w' : ℕ → ℝ}

def blend (w w' : ℕ → ℝ) (n : ℕ) := (w n + w' n)/2

theorem admissible_blend (hw : PrimeWeights x Z w) (hw' : PrimeWeights x Z w') :
    PrimeWeights x Z (blend w w') := by
  refine ⟨⟨hw.bound.1,fun n hn => ?_⟩,fun p hp hu => ?_⟩
  · obtain ⟨ha,hb,hc⟩ := hw.bound.2 n hn
    obtain ⟨ha',hb',hc'⟩ := hw'.bound.2 n hn
    unfold blend
    exact ⟨by linarith,by linarith,fun h => by linarith [hc h,hc' h]⟩
  · unfold blend
    linarith [hw.low p hp hu,hw'.low p hp hu]

theorem blend_norm (f : ℝ → ℂ) (w w' : ℕ → ℝ) (x Z : ℝ) (χ : DC q) :
    ‖experiment f w x Z q χ - experiment f w' x Z q χ‖^2 =
      2*‖experiment f w x Z q χ‖^2 + 2*‖experiment f w' x Z q χ‖^2 -
        4*‖experiment f (blend w w') x Z q χ‖^2 := by
  have he : experiment f w x Z q χ + experiment f w' x Z q χ =
      2 * experiment f (blend w w') x Z q χ := by
    simp only [experiment,evalSum,modulate,blend,Complex.ofReal_div,Complex.ofReal_add,
      Complex.ofReal_ofNat,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun n _ => by ring
  have hh := parallelogram_law_with_norm ℂ (experiment f w x Z q χ) (experiment f w' x Z q χ)
  rw [he,norm_mul,Complex.norm_ofNat] at hh
  linarith

/-- This is uniform in both sets of prime weights. The two sets may
depend on the modulus, interval, and sign. -/
theorem blend_close [NeZero q] (ha : accuracy f x Z ρ ε) (hw : PrimeWeights x Z w)
    (hw' : PrimeWeights x Z w') (hq : 2 < q) (hl : Z ≤ q*(Real.log Z)^(1-ρ)) (hu : (q:ℝ) ≤ Z)
    (hF : selection q Z ρ F M) :
    (∑ χ ∈ F, ‖experiment f w x Z q χ - experiment f w' x Z q χ‖^2) ≤
      8*ε*M*(Z*Real.log (x+Z)) := by
  have h₁ := (abs_le.mp (ha hw hq hl hu hF)).2
  have h₂ := (abs_le.mp (ha hw' hq hl hu hF)).2
  have h₃ := (abs_le.mp (ha (admissible_blend hw hw') hq hl hu hF)).1
  simp only [blend_norm,sum_sub_distrib,sum_add_distrib,← mul_sum]
  linarith

def normalizer (X : ℝ) := √(X * Real.log X)
def discrepancy (X : ℝ) (q : ℕ) (χ : DC q) :=
  ‖psi X q χ - theta X q χ‖ + ‖psi X q χ - count X q χ‖
def smallest (X : ℝ) (q : ℕ) (χ : DC q) :=
  min ‖psi X q χ‖ (min ‖theta X q χ‖ ‖count X q χ‖)
def largest (X : ℝ) (q : ℕ) (χ : DC q) :=
  max ‖psi X q χ‖ (max ‖theta X q χ‖ ‖count X q χ‖)

theorem normalizer_pos (hx : 1 < X) : 0 < normalizer X :=
  Real.sqrt_pos.mpr (mul_pos (zero_lt_one.trans hx) (Real.log_pos hx))

theorem normalizer_sq (hx : 1 < X) : normalizer X ^ 2 = X * Real.log X :=
  Real.sq_sqrt (mul_pos (zero_lt_one.trans hx) (Real.log_pos hx)).le

theorem experiment_psi (X : ℝ) (q : ℕ) :
    experiment (fun _ => 1) vonMangoldt 0 X q = psi X q := by
  funext χ
  rw [experiment,unit_twist,interval_zero]
  rfl

theorem experiment_theta (X : ℝ) (q : ℕ) :
    experiment (fun _ => 1) (on_primes logWeight) 0 X q = theta X q := by
  funext χ
  rw [experiment,unit_twist,supported_twist,localPrimes,interval_zero]
  rfl

theorem experiment_counts (X : ℝ) (q : ℕ) :
    experiment (fun _ => 1) (on_primes (fun _ => Real.log (0+X))) 0 X q = count X q := by
  funext χ
  rw [experiment,unit_twist,supported_twist,localPrimes,interval_zero]
  simp only [count,primes,twist,ones,Complex.ofReal_one,one_mul,mul_sum,zero_add]

theorem initial_close (hd : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], 2 < q →
      X ≤ q*(Real.log X)^(1-ρ) → (q:ℝ) ≤ X → ∀ {F : Finset (DC q)} {M}, selection q X ρ F M →
      (∑ χ ∈ F, ‖psi X q χ‖^2) ≤ (1+ε)*M*normalizer X^2 ∧
      (∑ χ ∈ F, discrepancy X q χ^2) ≤ 32*ε*M*normalizer X^2 := by
  filter_upwards [first_accurate one_bv hd he,eventually_ge_atTop (2:ℝ)] with X ht hx q hq hq'
    hl hu F M hF
  have t : Window 0 X := ⟨le_rfl,hx,by nlinarith⟩
  have h₁ := (abs_le.mp (ht t.mangoldt hq' hl hu hF)).2
  have h₂ := blend_close ht t.mangoldt t.theta hq' hl hu hF
  have h₃ := blend_close ht t.mangoldt t.counts hq' hl hu hF
  rw [experiment_psi,one_energy,mul_one,zero_add] at h₁
  rw [experiment_psi,experiment_theta,zero_add] at h₂
  rw [experiment_psi,experiment_counts,zero_add] at h₃
  rw [normalizer_sq t.lt]
  refine ⟨by linarith,?_⟩
  have hi (χ : DC q) :
      discrepancy X q χ^2 ≤ 2*‖psi X q χ-theta X q χ‖^2 + 2*‖psi X q χ-count X q χ‖^2 := by
    unfold discrepancy
    nlinarith [sq_nonneg (‖psi X q χ-theta X q χ‖-‖psi X q χ-count X q χ‖)]
  apply (sum_le_sum (fun χ _ => hi χ)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith

end
end PrimeVariance.AtOne
