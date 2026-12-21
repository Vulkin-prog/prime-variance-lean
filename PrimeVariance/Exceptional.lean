module

public import PrimeVariance.ExceptionalMultiples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exceptional set theorem for the variance and weighted primitive averages -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

namespace Exc

open scoped SchwartzMap
variable {X K P₀ P Q R H : ℝ} {a e u t h N j r d q : ℕ} {S U I : Finset ℕ}
  {b : ℕ → ℂ} {f : ℝ → ℂ} {Φ : 𝓢(ℝ, ℂ)} {c p : Sign}

variable {δ θ ν ε κ γ v τ : ℝ}

open MeasureTheory

def unitCut (x : ℝ) : ℂ := if x ≤ 1 then 1 else 0

theorem unitCut_bv : BoundedVariationOn unitCut (Set.Icc 0 2) := by
  let g (t : ℝ) := if t ≤ 1 then (-1:ℝ) else 0
  have hm : MonotoneOn g (Set.Icc 0 2) := by
    intro x _ y _ hxy
    unfold g
    split_ifs <;> linarith
  have hb : ∀ t ∈ Set.Icc (0:ℝ) 2, |g t| ≤ 1 := by
    intro t _
    unfold g
    split <;> norm_num
  have he : unitCut = (fun t : ℝ => -(t:ℂ)) ∘ g := by
    funext t
    simp only [unitCut,Function.comp_apply,g]
    split <;> simp
  rw [he]
  exact Complex.isometry_ofReal.lipschitzWith.neg.comp_boundedVariationOn
    (hm.boundedVariationOn hb)

theorem unitCut_energy : energyOn 2 unitCut = 1 := by
  have he : (fun t => ‖unitCut t‖^2) = (Set.Iic (1:ℝ)).indicator (fun _ => (1:ℝ)) := by
    funext t
    by_cases ht : t ≤ 1 <;> simp [unitCut,ht,Set.indicator]
  unfold energyOn
  rw [he,setIntegral_indicator measurableSet_Iic,Set.Ioc_inter_Iic, setIntegral_const,
    Real.volume_real_Ioc]
  norm_num

theorem unitCut_prime (hx : 0 < X) (χ : DC q) : primeSum unitCut 0 X 2 χ = A X χ := by
  have h₁ : initial X ⊆ initial (2*X) := by
    intro n hn
    obtain ⟨hp,hu⟩ := within_initial _ n hn
    exact (mem_initial (by positivity) _).mpr ⟨hp,by linarith⟩
  rw [primeSum,interval_start,← one_prime, primeSum, one_mul, interval_start]
  have he (n : ℕ) : (n:ℝ)/X ≤ 1 ↔ (n:ℝ) ≤ X := by rw [div_le_iff₀ hx,one_mul]
  rw [← sum_subset h₁ (f := fun n => mangoldtWeight (sample unitCut 0 X) n * χ n) ?_]
  · apply sum_congr rfl
    intro n hn
    simp [mangoldtWeight,sample,unitCut,he,(within_initial _ n hn).2]
  · intro n hn ho
    have hu : ¬ (n:ℝ) ≤ X := fun hh =>
      ho ((mem_initial hx.le n).mpr ⟨(within_initial _ n hn).1,hh⟩)
    simp [mangoldtWeight,sample,unitCut,he,hu]

theorem unitCut_lifted (hx : 0 < X) (q : ℕ) [NeZero q] :
    liftedMass q (primeSum unitCut 0 X 2) = V q X := by
  simp only [liftedMass,unitCut_prime hx,V_eq]


theorem Count.union {D E : Finset ℕ} (s : Scales X Q P δ) (hx : 2 ≤ X^(ν/2))
    (hD : Count D X Q P (ν/2)) (hE : Count E X Q P (ν/2)) : Count (D ∪ E) X Q P ν := by
  have hx' := s.Xpos
  have hs := signalScale_one s.Qpos P
  apply s.count
  apply (Nat.cast_le.mpr (card_union_le D E)).trans
  rw [Nat.cast_add]
  apply (add_le_add hD.bound hE.bound).trans
  rw [← two_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hs)
  apply (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ X^(ν/2))).trans_eq
  rw [← Real.rpow_add hx',add_halves]

/-- Theorem 1.3, strengthened to the whole tail with separate losses.
The first inequality uses the empirical centre.
The second part includes the full weighted variance in addition to the primitive averages. -/
def ExceptionalLower (f : ℝ → ℂ) : Prop :=
  ∀ δ ε ν : ℝ, 0 < δ → 0 < ε → 0 < ν →
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Scales X Q P δ →
      ∃ E : Finset ℕ, Count E X Q P ν ∧
        ∀ {q : ℕ}, ∀ [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          X*(Real.log (P*Q/X) - ε*Real.log X) ≤ V q X ∧
          Strong q (primeSum f 0 X 2) (X*(energyOn 2 f * Real.log (P*Q/X) - ε*Real.log X))

theorem exceptional (h : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2)) :
    ExceptionalLower f := by
  intro δ ε ν hd he hn
  filter_upwards [weighted h hf hd he (half_pos hn),weighted h unitCut_bv hd he (half_pos hn),
    (tendsto_rpow_atTop (half_pos hn)).eventually (eventually_ge_atTop 2)]
    with X hw hu hx Q P s
  obtain ⟨D,hD,hd'⟩ := hu s
  obtain ⟨E,hE,he'⟩ := hw s
  refine ⟨D ∪ E,Count.union s hx hD hE,?_⟩
  intro q hq₀ hq huq ho
  have ho' := not_or.mp (mt mem_union.mpr ho)
  have hv := (hd' hq huq ho'.1).1
  rw [unitCut_energy,one_mul,unitCut_lifted s.Xpos] at hv
  exact ⟨hv,he' hq huq ho'.2⟩



end Exc

end Mixed

end
end PrimeVariance
