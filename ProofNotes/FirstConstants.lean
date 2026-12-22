module

public import ProofNotes.LimitSample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Explicit constants in the first moment and in the common upper tail -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.AtOne
@[expose] public section

open Mixed Fractional Unweighted
variable {q d k n : ℕ} {σ : Sign} {X Y K H T R L C M D E b c a u v t y Z ρ η δ ε κ : ℝ}
variable {f : ℝ → ℂ}

open Endpoints
variable {F : Finset (DC q)} {G : Sums}

def fraction (t : ℝ) := (limit^((4:ℝ)/3)-t^((4:ℝ)/3))^3

theorem limit_sq : limit^2 = 1/(4*√2) := by
  apply (sq_eq_sq₀ (sq_nonneg _) (by positivity)).mp
  rw [← pow_mul,show 2*2=4 by decide,limit_four,div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem limit_moment : limit^((4:ℝ)/3) = (2:ℝ)^(-(5:ℝ)/3) := by
  have hh : ((2:ℝ)^(-(5:ℝ)/3))^3 = 1/32 := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hc := (power_four limit_pos.le).trans limit_four
  apply le_antisymm
  · by_contra! h
    linarith [pow_lt_pow_left₀ h (by positivity) (by decide : 3 ≠ 0)]
  · by_contra! h
    linarith [pow_lt_pow_left₀ h (Real.rpow_nonneg limit_pos.le _) (by decide : 3 ≠ 0)]

theorem fraction_pos (ht : 0 ≤ t) (ht' : t < limit) : 0 < fraction t :=
  pow_pos (sub_pos.mpr (Real.rpow_lt_rpow ht ht' (by norm_num))) _

theorem parameters (ha : a < limit^2) (he : 0 < ε) (ht : t < limit) (hc : c < fraction t) :
    ∃ b η : ℝ, 0 < b ∧ t < b ∧ b < limit ∧ 0 < η ∧ a ≤ √(b^4/(1+η)) ∧
      √(1+η) + η ≤ 1+ε ∧ c ≤ (b^((4:ℝ)/3) - t^((4:ℝ)/3))^3/(1+η)^2 := by
  let L : ℝ → ℝ := fun u => √((limit-u)^4/(1+u))
  let U : ℝ → ℝ := fun u => √(1+u)+u
  let R : ℝ → ℝ := fun u => ((limit-u)^((4:ℝ)/3) - t^((4:ℝ)/3))^3/(1+u)^2
  have hl : ContinuousAt L 0 := by unfold L; fun_prop (disch := norm_num)
  have hu : ContinuousAt U 0 := by unfold U; fun_prop
  have hr : ContinuousAt R 0 := by unfold R; fun_prop (disch := norm_num)
  have hl' : a < L 0 := by
    unfold L
    rw [sub_zero,add_zero,div_one,show limit^4 = (limit^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
    exact ha
  have hu' : U 0 < 1+ε := by simpa [U] using he
  have hr' : c < R 0 := by simpa [R,fraction] using hc
  have hx : ∀ᶠ u in 𝓝 (0:ℝ), 0 < limit-u ∧ t < limit-u ∧ a < L u ∧ U u < 1+ε ∧ c < R u := by
    filter_upwards [eventually_lt_nhds limit_pos,eventually_lt_nhds (sub_pos.mpr ht),
      hl.tendsto.eventually (eventually_gt_nhds hl'),
      hu.tendsto.eventually (eventually_lt_nhds hu'),
      hr.tendsto.eventually (eventually_gt_nhds hr')] with u hp hq h₁ h₂ h₃
    exact ⟨sub_pos.mpr hp,by linarith,h₁,h₂,h₃⟩
  have hh : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := eventually_mem_nhdsWithin
  obtain ⟨u,hp,hl,ht,h₁,h₂,h₃⟩ := (hh.and (hx.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨limit-u,u,hl,ht,sub_lt_self _ hp,hp,h₁.le,h₂.le,h₃.le⟩

theorem sixth : 1/6 < limit^2 := by
  by_contra! h
  have hi := pow_le_pow_left₀ (sq_nonneg _) h 2
  rw [← pow_mul,show 2*2=4 by decide,limit_four] at hi
  norm_num at hi

theorem eighth : 1/8 < limit := limit_criterion (by norm_num)

theorem sixty_fourth : 1/64 < fraction (1/8) := by
  have h₁ : 5/16 < limit^((4:ℝ)/3) := by
    by_contra! h
    have hi := pow_le_pow_left₀ (Real.rpow_nonneg limit_pos.le _) h 3
    rw [power_four limit_pos.le,limit_four] at hi
    norm_num at hi
  have h₂ : (1/8:ℝ)^((4:ℝ)/3) ≤ 1/16 := by
    by_contra! h
    have hi := pow_lt_pow_left₀ h (by norm_num) (by decide : 3 ≠ 0)
    rw [power_four (by norm_num)] at hi
    norm_num at hi
  have hh : 1/4 < limit^((4:ℝ)/3)-(1/8:ℝ)^((4:ℝ)/3) := by linarith
  unfold fraction
  exact lt_of_eq_of_lt (by norm_num : (1:ℝ)/64=(1/4:ℝ)^3)
    (pow_lt_pow_left₀ hh (by norm_num) (by decide))

end
end PrimeVariance.AtOne
