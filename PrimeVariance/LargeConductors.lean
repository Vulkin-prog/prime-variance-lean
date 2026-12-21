module

public import PrimeVariance.ChangeWidth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform lower bound after induction, including moduli congruent to two modulo four -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

variable {X J x Z U V δ ε γ κ E : ℝ} {q d : ℕ} {f : ℝ → ℂ}

theorem transfer_powers (hd : 0 < δ) (he : 0 < ε) (hE : 0 ≤ E) :
    ∃ γ κ : ℝ, γ < δ ∧ 3*γ ≤ δ ∧ 3/2*γ*E ≤ ε/4 ∧ 0 < κ ∧ 3*κ ≤ γ ∧ 5*κ ≤ 1/2 := by
  let γ := min (δ/4) (ε/(6*(E+1)))
  let κ := min (γ/4) (1/10)
  have hg : 0 < γ := lt_min (by positivity) (by positivity)
  have h₁ : γ ≤ δ/4 := min_le_left _ _
  have h₂ : γ*(6*(E+1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₃ : κ ≤ γ/4 := min_le_left _ _
  have h₄ : κ ≤ 1/10 := min_le_right _ _
  refine ⟨γ,κ,by linarith,by linarith,by linarith,lt_min (by positivity) (by positivity),
    by linarith,by linarith⟩

theorem transfer_analytic (hx : 1 < X) (h : Admissible q X Z U δ) (hd : 0 < δ)
    (he : 0 < ε) (hE : 0 ≤ E)
    (hγ : γ < δ) (hγ' : 3*γ ≤ δ) (hγE : 3/2*γ*E ≤ ε/4)
    (hκ : 3*κ ≤ γ) (hκ' : 5*κ ≤ 1/2)
    (hlog : 2*E + 4 ≤ ε/2*Real.log X) (hb : Bounds (2*X) (X^κ))
    (hl : Real.log X ≤ X^κ)
    {N : Finset ℕ} {a : ℕ → ℂ} (hN : Within N (2*X)) (ha : ∀ n ∈ N, ‖a n‖ ≤ X^κ)
    (hm : ∀ {d : ℕ} {V : ℝ}, Admissible d X Z V (δ/2) → d%4 ≠ 2 → ∀ σ,
      Z*(E*width d Z V - ε/4 * Real.log X) ≤ mean d σ (fun χ => ‖raw N a χ‖^2)) :
    Z*(E*width q Z U - ε * Real.log X) ≤ liftedMass q (raw N a) := by
  have : NeZero q := ⟨h.pos.ne'⟩
  have hz := h.Zpos
  have hx' := h.Xpos
  have hu := Real.log_nonneg hx.le
  have hK : (X^κ)^3 ≤ X^γ := by
    rw [← Real.rpow_mul_natCast hx'.le]
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    push_cast
    linarith
  have hK' : (X^κ)^5 ≤ Z := by
    apply le_trans _ (h.sqrt_bound hd)
    rw [← Real.rpow_mul_natCast hx'.le,Real.sqrt_eq_rpow]
    apply Real.rpow_le_rpow_of_exponent_le hx.le
    push_cast
    linarith
  let M := Z*(E*width q Z U - ε/2*Real.log X)
  have hq := (h.below.trans h.height).trans (show X ≤ 2*X by linarith)
  have hM : M ≤ Z*E*(X^κ) := by
    unfold M
    rw [mul_assoc Z E]
    apply mul_le_mul_of_nonneg_left _ hz.le
    exact (sub_le_self _ (by positivity)).trans (mul_le_mul_of_nonneg_left (h.width_le.trans hl) hE)
  refine le_trans ?_ (transfer hb hq hN ha (h.below_cutoff hx hγ) hK
    (by positivity) hM ?_)
  · unfold M
    linarith only [mul_le_mul_of_nonneg_left hlog hz.le,hK']
  · intro d hd' hcut h4 σ
    obtain ⟨V,hV,hw⟩ := h.retain (Nat.pos_of_mem_divisors hd')
      (Nat.le_of_dvd h.pos (Nat.dvd_of_mem_divisors hd')) hcut hγ'
    apply le_trans _ (hm hV h4 σ)
    apply mul_le_mul_of_nonneg_left _ hz.le
    linarith only [mul_le_mul_of_nonneg_left hw hE,mul_le_mul_of_nonneg_right hγE hu]

theorem transfer_range (hf : BoundedVariationOn f (Set.Icc 0 J)) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z U x : ℝ}, Grid x Z J (2*X) → Admissible q X Z U δ →
    (∀ {d : ℕ} {V : ℝ}, Admissible d X Z V (δ/2) → d%4 ≠ 2 → ∀ σ,
      Z*(energyOn J f*width d Z V - ε/4 * Real.log X) ≤
        mean d σ (fun χ => ‖primeSum f x Z J χ‖^2)) →
    Z*(energyOn J f*width q Z U - ε * Real.log X) ≤
      liftedMass q (primeSum f x Z J) := by
  have hE := energyOn_nonneg J f
  obtain ⟨γ,κ,hγ,hγ',hγE,hκ,hκ₁,hκ₂⟩ := transfer_powers hd he hE
  filter_upwards [eventually_gt_atTop (1:ℝ),bounds_twice hκ,bounds_range hκ,
    (tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop (radius f J)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2*energyOn J f + 4)/(ε/2)))]
    with X hx hb hb' hK hlog q Z U x g ha hm
  have ht := (div_le_iff₀ (by positivity)).mp hlog
  exact transfer_analytic hx ha hd he hE hγ hγ' hγE hκ₁ hκ₂ (by linarith) hb hb'.log
    g.within (a := sample f x Z) (fun n hn => ((g.samples hf).sup n hn).trans hK) hm

end Mixed

end
end PrimeVariance
