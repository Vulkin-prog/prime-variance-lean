module

public import PrimeVariance.Subdivision
public import PrimeVariance.OrdinaryPNT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The prime count used in the paper from a quantitative zeta input -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Height

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι κ : Type*} {F : Finset ι} {G : Finset κ} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G₀ V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o J b₁ b₂ l₁ l₂ r₁ r₂ : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {Λ₀ : ℕ → ℝ}
variable {W Φ : 𝓢(ℝ, ℂ)} {φ ψ : ℝ → ℂ}
variable {A₀ B₀ C₀ D₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ} {v₁ τ ρ ν ℓ₀ α : ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {t₀ i₀ j₀ : ℤ}

open MeasureTheory

open Vaughan Smooth
variable {l₀ v₀ p₀ u₀ s₀ N₀ t₁ : ℕ} {k₀ : ℤ} {U₀ : Finset ℤ}

/-- The extra unit compensates for the real endpoint in ψ. -/
theorem psi_endpoint (hh : PrimeMass T B) (hx : 0 ≤ x) (ht : x ≤ T) :
    |Chebyshev.psi x - x| ≤ B + 1 := by
  have he := hh ⌊x⌋₊ ((Nat.floor_le hx).trans ht)
  rw [Vaughan.psi_error] at he
  have hψ : Chebyshev.psi (⌊x⌋₊:ℝ) = Chebyshev.psi x := by
    rw [Chebyshev.psi,Chebyshev.psi,Nat.floor_natCast]
  rw [hψ] at he
  rw [← sub_add_sub_cancel _ (⌊x⌋₊:ℝ) _]
  refine (abs_add_le _ _).trans (add_le_add he ?_)
  rw [abs_le]
  constructor <;> linarith [Nat.floor_le hx,Nat.lt_floor_add_one x]

theorem theta_power (hh : ∀ᶠ X : ℝ in atTop, PrimeMass (2*X) (X^(11/20:ℝ))) :
    ∀ᶠ X : ℝ in atTop, ∀ {Z : ℝ}, 0 ≤ Z → Z ≤ X →
      |Chebyshev.theta (X+Z)-Chebyshev.theta X-Z| ≤ 5*X^(11/20:ℝ) := by
  obtain ⟨C,_,hc⟩ := powers_error
  filter_upwards [hh,eventually_ge_atTop (1:ℝ),
    scale_room (C := C) (by norm_num : (1/2:ℝ) < 11/20)] with X h hx hb Z hz hu
  have hx' := zero_lt_one.trans_le hx
  have ht := hc hx' hz hu
  rw [Real.sqrt_eq_rpow] at ht
  have h₁ := abs_le.mp (ht.trans hb)
  have h₂ := abs_le.mp (psi_endpoint h (by positivity : 0 ≤ X+Z) (by linarith))
  have h₃ := abs_le.mp (psi_endpoint h hx'.le (by linarith))
  have he := Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 11/20)
  rw [abs_le]
  constructor <;> linarith

theorem exp_dominates (ha : 0 < α) :
    ∀ᶠ X : ℝ in atTop, X^(-α) ≤ Real.exp (-(Real.log X)^(1/4:ℝ)) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (scale_room (C := 1/α) (by norm_num : (1/4:ℝ) < 1))] with X hx hX
  have hx' := zero_lt_one.trans hx
  rw [Real.rpow_one,one_div,inv_mul_eq_div,div_le_iff₀ ha] at hX
  rw [Real.rpow_def_of_pos hx',Real.exp_le_exp]
  linarith

/-- This proves the *statement* of the cited prime count by a different
route. In particular it does not assert the large-values theorem. -/
theorem prime_count_of_mass (hh : ∀ᶠ X : ℝ in atTop, PrimeMass (2*X) (X^(11/20:ℝ))) :
    PrimeCountGM := by
  intro δ hd
  refine ⟨7,by norm_num,?_⟩
  filter_upwards [theta_power hh,exp_dominates (by norm_num : (0:ℝ) < 1/100),
    scale_room (C := 5) (by norm_num : (11/20:ℝ) < 17/30),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop (1:ℝ)]
    with X ht hexp h₅ hlog hx Z hl hu
  have hx' := zero_lt_one.trans hx
  have hz : 0 < Z := lt_of_lt_of_le (by positivity) hl
  have hl' := (Real.rpow_le_rpow_of_exponent_le hx.le
    (by linarith : (17/30:ℝ) ≤ 17/30+δ)).trans hl
  have he := ht hz.le (hu.trans (Real.rpow_le_self_of_one_le hx.le (by norm_num)))
  obtain ⟨ha,hb⟩ := prime_log_weight hx' hz.le
  have hπ : primeIncrement X Z ≤ 2*Z := by
    apply le_of_mul_le_mul_right _ (Real.log_pos hx)
    linarith only [ha,(abs_le.mp he).2,h₅,hl',mul_le_mul_of_nonneg_left hlog hz.le]
  have h₁ : Z/X ≤ X^(-(1/100):ℝ) := by
    refine (div_le_div_of_nonneg_right hu hx'.le).trans_eq ?_
    rw [← Real.rpow_sub_one hx'.ne']
    norm_num
  have h₂ : X^(11/20:ℝ) ≤ Z * X^(-(1/100):ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl' (by positivity))
    rw [← Real.rpow_add hx']
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
  have hs : |primeIncrement X Z * Real.log X - Z| ≤ 7*Z*X^(-(1/100):ℝ) := by
    rw [abs_le] at he ⊢
    have hc := mul_le_mul hπ h₁ (by positivity) (by positivity)
    constructor <;> linarith only [ha,hb,hc,he.1,he.2,h₂,show 0 ≤ Z*X^(-(1/100):ℝ) by positivity]
  rw [← mul_div_cancel_right₀ (primeIncrement X Z) (Real.log_pos hx).ne',← sub_div,abs_div,
    abs_of_pos (Real.log_pos hx)]
  exact (div_le_self (abs_nonneg _) hlog).trans (hs.trans (mul_le_mul_of_nonneg_left hexp (by positivity)))

end Height


end
end PrimeVariance
