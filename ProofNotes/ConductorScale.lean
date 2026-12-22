module

public import ProofNotes.ConductorWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Budget for a growing list of prime weight conventions -/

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

/-- The factor on the left allows the errors for up to log^α X
different prime weights to be summed at the same modulus. -/
theorem budget (ha' : α < 1) (hk : 0 < κ) (ht : α+κ < ρ)
    (hC : 0 < C) (B : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], X ≤ q*(Real.log X)^(1-ρ) →
      (Real.log X)^α * (5*C*(258*(2*X)*B^2) +
        5*C^2*((Real.log (2*X))^κ*(B^2*Cdiff*(2*X)^2))/q) ≤ ε*(X*Real.log X) := by
  let D := 5*C^2*2^κ*(B^2*Cdiff*4)
  have hh : α+κ+(1-ρ) < 1 := by linarith
  filter_upwards [Real.tendsto_log_atTop.eventually
      (Unweighted.small_power (B := 5*C*516*B^2) ha' (half_pos he)),
    Real.tendsto_log_atTop.eventually (Unweighted.small_power (B := D) hh (half_pos he)),
    eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with X hs hv hx hL q hq hl
  have hp := zero_lt_one.trans_le hL
  have h₀ : 0 < X := by linarith
  have hc := Cdiff_nonneg
  have hq' := NeZero.pos q
  have hu : 0 < Real.log (2*X) := Real.log_pos (by linarith)
  have hi := Real.rpow_le_rpow hu.le (double_log hx) hk.le
  rw [Real.mul_rpow (by norm_num) hp.le] at hi
  rw [Real.rpow_add hp,Real.rpow_add hp] at hv
  have h₁ : (Real.log X)^α * (5*C^2*((Real.log (2*X))^κ*(B^2*Cdiff*(2*X)^2))/q) ≤
      ε/2*(X*Real.log X) := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    calc
      _ ≤ D*(Real.log X)^α*(Real.log X)^κ*X*X := by
        unfold D
        linarith only [mul_le_mul_of_nonneg_left hi
          (by positivity : 0 ≤ (Real.log X)^α*5*C^2*B^2*Cdiff*(2*X)^2)]
      _ ≤ D*(Real.log X)^α*(Real.log X)^κ*X*(q*(Real.log X)^(1-ρ)) := by
        have hD : 0 ≤ D := by unfold D; positivity
        exact mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ X*q)]
  rw [mul_add]
  linarith only [h₁,mul_le_mul_of_nonneg_right hs h₀.le]

def target (f : ℝ → ℂ) (X : ℝ) (q : ℕ) (F : Finset (DC q)) :=
  ∑ χ ∈ F, ‖AtOne.weighted f X q χ‖^2

def diff (f : ℝ → ℂ) (X : ℝ) (g : ℕ → ℝ) (χ : DC q) :=
  ‖AtOne.weighted f X q χ - twistAt f X g χ‖

theorem uniform_weight (ha : 0 ≤ α) (ha' : α < 1) (hr : α < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : ℝ → ℂ}, BoundedVariationOn f (Set.Icc 0 2) → 0 < energyOn 2 f →
      ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], X ≤ q*(Real.log X)^(1-ρ) → (q:ℝ) ≤ X →
        q%4 ≠ 2 → ∀ σ, let F := family q σ
        let M := (F.card:ℝ)
        0 < M ∧ target f X q F ≤ C*M*scale f X^2 ∧
        ∀ {g}, PrimeWeights 0 (2*X) g →
          (Real.log X)^α * (∑ χ ∈ F, diff f X g χ^2) ≤ ε^2*M*scale f X^2 := by
  let κ := (ρ-α)/2
  have hk : 0 < κ := half_pos (sub_pos.mpr hr)
  have ht : α+κ < ρ := by unfold κ; linarith
  obtain ⟨C,hC,h⟩ := energy_bound hk
  refine ⟨20*C+1,by linarith,?_⟩
  intro f hf he ε hε
  let B := radius f 2
  let η := min 1 (ε^2) * energyOn 2 f
  have hη : 0 < η := by unfold η; positivity
  have hη₁ : η ≤ energyOn 2 f := mul_le_of_le_one_left he.le (min_le_left _ _)
  have hη₂ : η ≤ ε^2*energyOn 2 f := mul_le_mul_of_nonneg_right (min_le_right _ _) he.le
  have ht' : Tendsto (fun X : ℝ => 2*X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [ht'.eventually h,ht'.eventually uniform_diagonal,ht'.eventually diagonal_gap,
    budget ha' hk ht hC B hη,reference_two hf he,large_moduli (ha.trans_lt hr),
    eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with X hu hd hg hb hv hm hx hl q hq hlo hhi h4 σ
  have hp : 0 < X := by linarith
  have hx' : 1 < X := by linarith
  have hq' := NeZero.pos q
  have hL := zero_lt_one.trans_le hl
  have hh : 1 ≤ (Real.log X)^α := Real.one_le_rpow hl ha
  have h₂ : (q:ℝ) ≤ 2*X := by linarith
  have t : Window 0 (2*X) := ⟨le_rfl,by linarith,by nlinarith⟩
  have hs := hm hlo h4 σ
  have hs' : (0:ℝ) < (family q σ).card := Nat.cast_pos.mpr hs
  have hz : ∀ n ∈ interval 0 (2*X), ‖sample f 0 X n‖ ≤ B := (two_grid hx'.le).samples hf |>.sup
  have h₀ := hb hlo
  have hh' : 0 < Real.log (2*X) := Real.log_pos (by linarith)
  have hcd := Cdiff_nonneg
  refine ⟨hs',?_,?_⟩
  · have hi := hu t t.mangoldt.bound (modulate_bound t.mangoldt hz) q h₂ σ hs
    have hj := (abs_le.mp (hd t t.mangoldt hz q h₂)).2
    have h₁ := (le_mul_of_one_le_left (by positivity) hh).trans h₀
    rw [mean,div_le_iff₀ hs'] at hi
    have hc : η*(X*Real.log X) ≤ scale f X^2 := by
      rw [scale_sq _ hx']
      exact mul_le_mul_of_nonneg_right hη₁ (by positivity)
    apply hi.trans
    have hw := h₁.trans hc
    have hk' : 0 ≤ C*X*B^2 := by positivity
    rw [mul_right_comm _ ((family q σ).card:ℝ)]
    exact mul_le_mul_of_nonneg_right (by
      linarith only [hk',hw,mul_le_mul_of_nonneg_left hj hC.le,
        mul_le_mul_of_nonneg_left hv hC.le]) hs'.le
  · intro g hw
    have hi := hu t (adm_difference t.mangoldt hw) (sub_bound hz _ _) q h₂ σ hs
    have hj := hg t t.mangoldt hw hz q h₂
    simp only [mean,sub_eval,div_le_iff₀ hs'] at hi
    apply (mul_le_mul_of_nonneg_left hi (zero_le_one.trans hh)).trans
    rw [← mul_assoc,mul_right_comm (ε^2) ((family q σ).card:ℝ)]
    apply mul_le_mul_of_nonneg_right _ hs'.le
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 5*C)) le_rfl) (zero_le_one.trans hh))
    apply h₀.trans
    rw [scale_sq _ hx',← mul_assoc (ε^2)]
    exact mul_le_mul_of_nonneg_right hη₂ (by positivity)

end
end PrimeVariance.ConductorSieve
