module

public import PrimeVariance.LargeConductors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Individual moduli and the two centres in Theorem 1.1 -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

open MeasureTheory
open scoped SchwartzMap

variable {X J L x Z U P₀ P δ ε : ℝ} {q : ℕ} {σ : Sign} {f : ℝ → ℂ}

/-- Primitive lower bounds for the initial interval, also for a shorter
support of length one. -/
theorem initial_lower (hJ : 1 ≤ J) (hJ' : J ≤ 2)
    (hf : BoundedVariationOn f (Set.Icc 0 J)) (hδ : 0 < δ) (he : 0 < ε)
    (h : ∀ (Φ : 𝓢(ℝ, ℂ)), Cutoff Φ J → ∀ L : ℝ, 0 < L → MainPairing f Φ J L) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {U : ℝ}, Admissible q X X U δ → q%4 ≠ 2 → ∀ σ,
      X*(energyOn J f*width q X U - ε * Real.log X) ≤
        mean q σ (fun χ => ‖primeSum f 0 X J χ‖^2) := by
  obtain ⟨L,Φ,hL,hΦ,ha⟩ := conditional_lower hJ hf hδ he h
  filter_upwards [ha, cost_initial (δ := δ) hL hΦ] with X h₁ h₂ q U hg h4 σ
  have hx := hg.height_one
  have g : Grid 0 X J (2*X) := ⟨le_rfl,hx,zero_le_one.trans hJ,hJ',by
    rw [zero_add]; exact mul_le_mul_of_nonneg_right hJ' hg.Xpos.le,by linarith⟩
  exact h₁ g hg h4 σ (h₂ hg h4 σ)

theorem one_bv : BoundedVariationOn (fun _ : ℝ => (1:ℂ)) (Set.Icc 0 1) := by
  have he : ((fun _ : ℝ => (1:ℂ)) '' Set.Icc 0 1).Subsingleton :=
    fun a ha b hb => by
      obtain ⟨_,_,rfl⟩ := ha
      obtain ⟨_,_,rfl⟩ := hb
      rfl
  change eVariationOn _ _ ≠ ⊤
  rw [eVariationOn.constant_on he]
  exact ENNReal.zero_ne_top

theorem one_energy : energyOn 1 (fun _ => 1) = 1 := by
  simp only [energyOn,norm_one,one_pow,setIntegral_const,Real.volume_real_Ioc]
  norm_num

theorem one_prime (X : ℝ) (χ : DC q) : primeSum (fun _ => 1) 0 X 1 χ = A X χ := by
  simp only [primeSum,one_mul,interval_start,mangoldtWeight,sample,mul_one,A,twist]

theorem one_lifted (X : ℝ) (q : ℕ) [NeZero q] :
    liftedMass q (primeSum (fun _ => 1) 0 X 1) = V q X := by
  simp only [liftedMass,one_prime,V_eq]

/-- The two assertions of Theorem 1.1 with the same threshold.
The upper restriction on δ is unnecessary for this formulation. -/
def IndividualLower : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, ∀ [NeZero q],
    X^(2/3 + δ) ≤ (q:ℝ) → (q:ℝ) ≤ X →
    let M := X * Real.log ((q:ℝ)^(3/2:ℝ) / X) - ε * X * Real.log X
    M ≤ V q X ∧ M ≤ ∑ a, (psi q X a - X / q.totient)^2

theorem individual_of_pairing
    (h : ∀ (Φ : 𝓢(ℝ, ℂ)), Cutoff Φ 1 → ∀ L : ℝ, 0 < L → MainPairing (fun _ => 1) Φ 1 L) :
    IndividualLower := by
  intro δ ε hδ he
  have hi := initial_lower le_rfl (by norm_num) one_bv (half_pos hδ)
    (show 0 < ε/4 by positivity) h
  filter_upwards [hi, transfer_range one_bv hδ he,eventually_ge_atTop (1:ℝ)]
    with X h₁ h₂ hx q hq₀ hq hqX
  have hg := full_admissible hδ hx hq hqX
  have g : Grid 0 X 1 (2*X) := ⟨le_rfl,hx,by norm_num,by norm_num,by linarith,by linarith⟩
  have hl := h₂ g hg h₁
  rw [one_energy,one_mul,one_lifted,full_width hg.pos hg.Xpos] at hl
  have heq : X * Real.log ((q:ℝ)^(3/2:ℝ) / X) - ε * X * Real.log X ≤ V q X := by
    linarith only [hl]
  exact ⟨heq,heq.trans (V_le_shift _ _)⟩

theorem UniformTwists.individual (h : UniformTwists) : IndividualLower :=
  individual_of_pairing fun _ hΦ _ hl => h.main le_rfl one_bv hΦ hl

end Mixed

end
end PrimeVariance
