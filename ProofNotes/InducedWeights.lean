module

public import ProofNotes.InducedHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lifting the sums for bounded variation samples, logarithmic and ordinary primes -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.AtOne
@[expose] public section

open Mixed Fractional Unweighted
variable {q d k n : ℕ} {σ : Sign} {X Y K H T R L C M D E b c a u v t y Z ρ η δ ε κ : ℝ}
variable {f : ℝ → ℂ}

variable {F G : Sums}

def sampled (J : ℝ) (g : ℝ → ℝ → ℂ) : Sums :=
  fun X q => primeSum (g X) 0 X J (q := q)

def weighted (f : ℝ → ℂ) : Sums := sampled 2 (fun _ => f)

def psi : Sums := fun X q => A X (q := q)
def theta : Sums := fun X q => twist (primes X) logWeight (q := q)
def count : Sums := fun X q χ => (Real.log X:ℂ) * twist (primes X) ones (q := q) χ

theorem portable_of_close (ha : portable F)
    (hC : 0 < C) (h : ∀ {X : ℝ}, 1 < X → ∀ {q : ℕ} (χ : DC q),
      ‖F X q χ - G X q χ‖ ≤ C*√X) : portable G := by
  obtain ⟨B,hB,hb⟩ := ha
  refine ⟨2*C+B,by positivity,?_⟩
  filter_upwards [hb,eventually_gt_atTop (1:ℝ)] with X ht hx q d hq hu hd χ
  let ψ := DirichletCharacter.changeLevel hd χ
  have he := h hx χ
  rw [norm_sub_rev] at he
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F X d χ) _).trans
  apply (add_le_add he ((norm_sub_le_norm_sub_add_norm_sub _ (F X q ψ) _).trans
      (add_le_add (ht hu hd χ) (h hx ψ)))).trans
  exact le_of_eq (by ring)

theorem portable_sample {J : ℝ} (hl : 1 ≤ J) (hu : J ≤ 2) {g : ℝ → ℝ → ℂ}
    (h : ∀ {X : ℝ}, 1 < X → BoundedVariationOn (g X) (Set.Icc 0 J) ∧ radius (g X) J ≤ C) :
    portable (sampled J g) := by
  have hk : (0:ℝ) < 1/4 := by norm_num
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [bounds_twice hk,(tendsto_rpow_atTop hk).eventually (eventually_ge_atTop C),
    eventually_gt_atTop (1:ℝ)] with X hb hc hx q d hq hq' hd χ
  have hp := zero_lt_one.trans hx
  have hg : Grid 0 X J (2*X) :=
    ⟨le_rfl,hx.le,zero_le_one.trans hl,hu,by rw [zero_add]; gcongr,by linarith⟩
  obtain ⟨hf,hr⟩ := h hx
  have ht := lift_error hb (by linarith : (q:ℝ) ≤ 2*X) hg.within (a := sample (g X) 0 X)
    (fun n hn => ((hg.samples hf).sup n hn).trans (hr.trans hc)) hd χ
  rw [← Real.rpow_mul_natCast hp.le,show (1/4:ℝ)*((2:ℕ):ℝ)=1/2 by norm_num,
    ← Real.sqrt_eq_rpow,norm_sub_rev] at ht
  exact ht

theorem portable_weighted (hf : BoundedVariationOn f (Set.Icc 0 2)) : portable (weighted f) :=
  portable_sample (by norm_num) le_rfl (C := radius f 2) (fun _ => ⟨hf,le_rfl⟩)

theorem portable_theta : portable theta := by
  obtain ⟨C,hC,h⟩ := uniform_errors
  apply portable_of_close (portable_weighted Exc.unitCut_bv) hC
  intro X hx q χ
  simpa only [weighted,sampled,Exc.unitCut_prime (zero_lt_one.trans hx),theta] using (h hx χ).1

theorem portable_count : portable count := by
  obtain ⟨C,hC,h⟩ := uniform_errors
  exact portable_of_close
    (portable_sample le_rfl (by norm_num) (g := clipped) (C := variationCap)
      (fun hx => clipped_control hx)) hC (fun {_} hx {_} χ => (h hx χ).2)

theorem psi_eq (hx : 0 < X) : weighted Exc.unitCut X = psi X := by
  funext q χ
  exact Exc.unitCut_prime hx _

theorem weighted_primitive (hk : 2 ≤ k) (hf : BoundedVariationOn f (Set.Icc 0 2)) :
    primitiveLower k (weighted f) (energyOn 2 f) := Fractional.lower hk hf

theorem psi_primitive (hk : 2 ≤ k) : primitiveLower k psi 1 := by
  intro δ ε hd he
  filter_upwards [weighted_primitive hk Exc.unitCut_bv δ ε hd he,
    eventually_gt_atTop (0:ℝ)] with X ht hx q hu h4 hh σ
  simpa only [psi_eq hx,Exc.unitCut_energy] using ht hu h4 hh σ

theorem theta_primitive (hk : 2 ≤ k) : primitiveLower k theta 1 := by
  intro δ ε hd he
  filter_upwards [fractional_theta hk hd he] with X ht q hu h4 hh σ
  simpa only [factor,Real.sqrt_one,mul_one,theta] using ht hu h4 hh σ

theorem count_primitive (hk : 2 ≤ k) : primitiveLower k count 1 := by
  intro δ ε hd he
  filter_upwards [fractional_primes hk hd he,eventually_gt_atTop (1:ℝ)]
    with X ht hx q hu h4 hh σ
  have hl := Real.log_pos hx
  have h := mul_le_mul_of_nonneg_left (ht hu h4 hh σ) hl.le
  rw [← mul_assoc,mul_comm (Real.log X),sqrt_cancel hx] at h
  have et : (twist (primes X) ones (q := q)) = (fun χ => ∑ p ∈ primes X, χ p) := by
    funext χ
    simp only [twist,ones,Complex.ofReal_one,one_mul]
  unfold count
  rw [factor,Real.sqrt_one,mul_one,
    norm_factor (by omega : 0 < k) hl.le,et]
  exact h

/-- The factor in Theorem 12.1 for all nonprincipal characters of the
specified parity at any modulus with positive height. -/
theorem weighted_signs (hk : 2 ≤ k) (hf : BoundedVariationOn f (Set.Icc 0 2)) :
    partLower k (weighted f) (energyOn 2 f) :=
  induce hk (portable_weighted hf) (weighted_primitive hk hf)

theorem psi_signs (hk : 2 ≤ k) : partLower k psi 1 := by
  intro δ ε hd he
  filter_upwards [weighted_signs hk Exc.unitCut_bv δ ε hd he,
    eventually_gt_atTop (0:ℝ)] with X ht hx q hq hu hh σ
  simpa only [psi_eq hx,Exc.unitCut_energy] using ht hu hh σ

theorem theta_signs (hk : 2 ≤ k) : partLower k theta 1 :=
  induce hk portable_theta (theta_primitive hk)

theorem count_signs (hk : 2 ≤ k) : partLower k count 1 :=
  induce hk portable_count (count_primitive hk)

end
end PrimeVariance.AtOne
