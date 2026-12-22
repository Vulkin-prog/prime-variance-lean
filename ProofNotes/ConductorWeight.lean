module

public import ProofNotes.ConductorFirst
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The support and scale in Corollary 12.2 -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open Endpoints AtOne
variable {z : ℕ → ℂ} {g h : ℕ → ℝ} {F : Finset (DC q)} {t₀ : ℝ} {f : ℝ → ℂ}

open Mixed MeasureTheory
variable {α β γ ξ : ℝ}

def scale (f : ℝ → ℂ) (X : ℝ) := √(energyOn 2 f) * normalizer X

def twistAt (f : ℝ → ℂ) (X : ℝ) (g : ℕ → ℝ) (χ : DC q) :=
  evalSum (interval 0 (2*X)) (modulate g (sample f 0 X)) χ

theorem twist_mangoldt (f : ℝ → ℂ) (X : ℝ) (χ : DC q) :
    twistAt f X vonMangoldt χ = AtOne.weighted f X q χ := rfl

theorem scale_pos (he : 0 < energyOn 2 f) (hx : 1 < X) : 0 < scale f X :=
  mul_pos (Real.sqrt_pos.mpr he) (normalizer_pos hx)

theorem scale_sq (f : ℝ → ℂ) (hx : 1 < X) :
    scale f X ^ 2 = energyOn 2 f * (X*Real.log X) := by
  rw [scale,mul_pow,Real.sq_sqrt (energyOn_nonneg _ _),normalizer_sq hx]

theorem square_bv_two (hf : BoundedVariationOn f (Set.Icc 0 2)) :
    BoundedVariationOn (squareWeight f) (Set.Icc 0 2) := by
  have hh : squareWeight f = f • ((starRingEnd ℂ) ∘ f) := by
    funext t
    simp only [squareWeight,smul_eq_mul,Pi.mul_apply,Function.comp_apply,Complex.mul_conj',
      Complex.ofReal_pow]
  rw [hh]
  exact hf.smul (Complex.isometry_conj.lipschitzWith.comp_boundedVariationOn hf)

theorem two_grid (hx : 1 ≤ X) : Grid 0 X 2 (2*X) :=
  ⟨le_rfl,hx,by norm_num,le_rfl,by rw [zero_add],by linarith⟩

theorem square_energy (hf : BoundedVariationOn f (Set.Icc 0 2)) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      |(∑ n ∈ interval 0 (2*X), Λ n * ‖sample f 0 X n‖^2) - X*energyOn 2 f| ≤ ε*X := by
  let C := radius (squareWeight f) 2
  have hc : 0 ≤ C := radius_nonneg _ _
  let η := ε/(8*(C+1))
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [Vaughan.prime_mass hη,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/η)]
    with X hp hx hx'
  have hg := two_grid hx
  have h₁ : 1 ≤ η*X := by rw [mul_comm]; exact (div_le_iff₀ hη).mp hx'
  have hh := hg.weighted (by norm_num) (by positivity) hp (square_bv_two hf)
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)] at hh
  have hw : |(∑ n ∈ interval 0 (2*X), Λ n * ‖sample f 0 X n‖^2) - X*energyOn 2 f| ≤
      4*(η*X+1)*C := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    simpa only [mangoldtWeight,sample,squareWeight,Complex.ofReal_sub,Complex.ofReal_sum,
      Complex.ofReal_mul,energyOn,integral_complex_ofReal,C] using hh
  apply hw.trans
  calc
    _ ≤ 4 * (η*X+η*X) * (C+1) := by gcongr; linarith
    _ = _ := by unfold η; field_simp; ring

theorem double_log (hx : 2 ≤ X) : Real.log (2*X) ≤ 2*Real.log X := by
  have hp : (0:ℝ) < X := by linarith
  rw [Real.log_mul (by norm_num) hp.ne']
  linarith [Real.log_le_log (by norm_num) hx]

theorem reference_two (hf : BoundedVariationOn f (Set.Icc 0 2)) (he : 0 < energyOn 2 f) :
    ∀ᶠ X : ℝ in atTop, reference 0 (2*X) (sample f 0 X) ≤ 4*scale f X^2 := by
  filter_upwards [square_energy hf he,eventually_ge_atTop 2] with X ht hx
  have hp : (0:ℝ) < X := by linarith
  have h₀ : 0 < Real.log (2*X) := Real.log_pos (by linarith)
  have he' := (abs_le.mp ht).2
  rw [reference,zero_add,scale_sq _ (by linarith)]
  linarith only [mul_le_mul_of_nonneg_left he' h₀.le,
    mul_le_mul_of_nonneg_right (double_log hx) (mul_pos hp he).le]

end
end PrimeVariance.ConductorSieve
