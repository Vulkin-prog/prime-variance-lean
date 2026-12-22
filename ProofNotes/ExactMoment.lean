module

public import ProofNotes.ExactError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An explicit reciprocal dependence on the endpoint margin -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open Endpoints Mixed Unweighted
variable {x : ℝ} {a₁ a₂ z : ℕ → ℂ} {g h : ℕ → ℝ} {S : Finset ℕ}

open AtOne MeasureTheory
variable {F : Finset (DC q)} {t₀ α β : ℝ} {f : ℝ → ℂ} {G : Finset (ℕ → ℝ)}

theorem mangoldt_diag (t : Endpoints.Window x Z) (q : ℕ) (z : ℕ → ℂ) :
    Endpoints.diagonal q (interval x Z) (modulate vonMangoldt z) ≤ reference x Z z := by
  rw [reference,mul_sum,Endpoints.diagonal]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (units_sub _ _) (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun n hn => ?_
  have hi := (t.mangoldt.bound.2 n hn).2.1
  have hh : 0 ≤ Λ n := vonMangoldt_nonneg
  rw [modulate,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,sq (Λ n),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi hh) (sq_nonneg _)

theorem precise_reference (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, reference 0 (2*X) (sample f 0 X) ≤
      (energyOn 2 f+ε)*(X*Real.log X) := by
  filter_upwards [square_energy hf (show 0 < ε/3 by positivity),eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.log 2*energyOn 2 f/(ε/3)))]
    with X hs hx ht
  have hp : 0 < X := by linarith
  have hl : 0 < Real.log (2*X) := Real.log_pos (by linarith)
  have he' := (abs_le.mp hs).2
  rw [div_le_iff₀ (by positivity)] at ht
  have hh := mul_le_mul_of_nonneg_left he' hl.le
  have hi := mul_le_mul_of_nonneg_left (double_log hx) (show 0 ≤ ε/3*X by positivity)
  rw [reference,zero_add]
  rw [Real.log_mul (by norm_num) hp.ne'] at hi hh ⊢
  linarith only [hi,hh,mul_le_mul_of_nonneg_right ht hp.le]

/-- The diagonal coefficient in the second moment of Aχ(f) is at most
4/ρ in the uniform limit superior over the logarithmic range. -/
theorem linear_endpoint (hr : 0 < ρ) (hr' : ρ ≤ 1) (hC : 4/ρ < C) :
    atEndpoint ρ C := by
  intro f hf he
  obtain ⟨D,h₁,h₂⟩ := exists_between hC
  have hp : 0 < D := lt_trans (by positivity) h₁
  let B := radius f 2
  let ε := (C-D)*energyOn 2 f/(D+4*B^2)
  have he' : 0 < ε := div_pos (mul_pos (sub_pos.mpr h₂) he) (by positivity)
  have hb : D*(energyOn 2 f+ε)+4*ε*B^2 = C*energyOn 2 f := by
    have hh : ε*(D+4*B^2) = (C-D)*energyOn 2 f := div_mul_cancel₀ _ (by positivity)
    linarith only [hh]
  have ht : Tendsto (fun X : ℝ => 2*X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually (signed_energy hr hr' h₁ he'),precise_reference hf he',
    large_moduli hr,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (2:ℝ)] with X hs hv hm hL hx q hq hl hu h4 σ
  have hx' : 1 < X := by linarith
  have hx₀ := zero_lt_one.trans hx'
  have hn := hm hl h4 σ
  have hn' : (0:ℝ) < (family q σ).card := Nat.cast_pos.mpr hn
  have t : Endpoints.Window 0 (2*X) := ⟨le_rfl,by linarith,by nlinarith⟩
  have hz : ∀ n ∈ interval 0 (2*X), ‖sample f 0 X n‖ ≤ B :=
    ((two_grid hx'.le).samples hf).sup
  have hw := twice_range hx' hL hl
  rw [min_eq_left hr'] at hw
  have hi := hs t t.mangoldt.bound (modulate_bound t.mangoldt hz) hw (by linarith) h4 σ hn
  rw [mean,div_le_iff₀ hn'] at hi
  refine ⟨hn',hi.trans ?_⟩
  rw [mul_right_comm C,scale_sq _ hx']
  apply mul_le_mul_of_nonneg_right _ hn'.le
  have hh := (mangoldt_diag t q (sample f 0 X)).trans hv
  linarith only [mul_le_mul_of_nonneg_left hh hp.le,
    mul_le_mul_of_nonneg_left (double_log hx) (by positivity : 0 ≤ ε*B^2*2*X),
    congrArg (fun z => z*(X*Real.log X)) hb]

theorem whole_ball_linear (hr : 0 < ρ) (hr' : ρ ≤ 1) (hC : 4/ρ < C) :
    ballResult ρ C := by
  have hC' : 1 ≤ C := le_trans ((le_div_iff₀ hr).mpr (by linarith)) hC.le
  intro f hf he a t c ε ha ht ht' hc hε
  exact ball_result_of_endpoint hr hC' (linear_endpoint hr hr' hC) hf he ha ht ht' hc hε

end
end PrimeVariance.ConductorSieve
