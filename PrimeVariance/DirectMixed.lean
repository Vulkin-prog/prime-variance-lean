module

public import PrimeVariance.DirectStage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Proposition 2.1 by Vaughan’s identity, without zero estimates -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Vaughan

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}
variable {l₀ v₀ p₀ u₀ t₀ s₀ N₀ : ℕ} {k₀ : ℤ}

open Exc Smooth

open Translate

variable {F₀ : ℝ → ℂ}

theorem stages (hl : 1 ≤ D) (hu : D ≤ 2) (hf : BoundedVariationOn F₀ (Set.Icc 0 D)) (hΦ : Cutoff Φ 2)
    (he : 0 < ε) : ∀ᶠ X : ℝ in atTop, ∃ A, Stage X A (X^ε) D F₀ Φ := by
  obtain ⟨A,hA⟩ := shifts hΦ
  let δ := min (ε/6) 1
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨B,hB,hb⟩ := divisor_bound hd
  have ht := tendsto_rpow_atTop he
  filter_upwards [eventually_ge_atTop (2:ℝ),bounds_twice he,
    ht.eventually (eventually_ge_atTop 64),ht.eventually (eventually_ge_atTop (16*A)),
    ht.eventually (eventually_ge_atTop (448*B*A^2)),
    ht.eventually (eventually_ge_atTop (radius F₀ D)),
    ht.eventually (eventually_ge_atTop (cutoffSize Φ))] with X hx h h₁ h₂ h₃ h₄ h₅
  refine ⟨A,h,⟨by linarith,h₁,h.log,h₂,δ,B,hd,min_le_right _ _,hB,hb,h₃,?_⟩,hl,hu,hf,h₄,hΦ,hA,h₅⟩
  have hx' : 0 < X := by linarith
  calc
    _ ≤ ((X^2)^3)^δ :=
      Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by positivity) (by nlinarith) 3) hd.le
    _ = X^(6*δ) := by
      rw [← pow_mul,← Real.rpow_natCast_mul hx'.le]
      norm_num
    _ ≤ X^ε := Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by linarith [show δ ≤ ε/6 from min_le_left _ _])

/-- An estimate at finite power loss, uniform in every band and its coefficients. -/
theorem direct_pairing (hl : 1 ≤ D) (hu : D ≤ 2) (hf : BoundedVariationOn F₀ (Set.Icc 0 D)) (hΦ : Cutoff Φ 2)
    (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {H P₀ P : ℝ}, Gap q X X H P₀ P →
      ∀ {R : ℝ}, 1 ≤ R → R^16 ≤ H →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P (X^ε) → ∀ σ : Sign,
      ‖(∑ χ ∈ family q σ, primeSum F₀ 0 X D χ * conj (testSum I b Φ 0 X χ)) -
        (family q σ).card * diagonal F₀ 0 X D I b Φ‖ ≤ q * X * ((X^ε)^32/R) := by
  have hw : Cutoff (conjugate Φ) 2 := fun t ht => hΦ t (fun h => ht (by simp [h]))
  filter_upwards [stages hl hu hf hw he] with X hh q H P₀ P g R hr hu I b hi σ
  obtain ⟨A,h⟩ := hh
  rw [error_eq,interval_start]
  exact (h.finite g hr hu hi.conjugate σ).trans (finite_cost g hr hu h.allowance.large)

/-- The normalized assertion with the power saving κ specified directly. -/
def DirectMixed (F : ℝ → ℂ) (Φ : 𝓢(ℝ,ℂ)) (L κ : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q : ℝ) ≤ X →
    ∀ {P₀ P : ℝ}, X/q * X^L ≤ P₀ → P₀ ≤ P → P ≤ Real.sqrt q * X^(-L) →
    ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P ((Real.log X)^3) → ∀ σ : Sign,
    ‖(∑ χ ∈ family q σ, primeSum F 0 X 2 χ * conj (test I b Φ X χ)) / q -
      (((family q σ).card : ℂ) / q) * diagonal F 0 X 2 I b Φ‖ ≤ X ^ (1-κ)

/-- Any κ below λ/16 works in the mixed estimate by this argument. -/
theorem proposition_2_1 (hf : BoundedVariationOn F₀ (Set.Icc 0 2)) (hΦ : Cutoff Φ 2)
    (hL : 0 < L) {κ : ℝ} (hk : κ < L/16) : DirectMixed F₀ Φ L κ := by
  let ε := (L/16-κ)/32
  have he : 0 < ε := div_pos (sub_pos.mpr hk) (by norm_num)
  filter_upwards [direct_pairing (by norm_num) le_rfl hf hΦ he,log_cube he,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hL).eventually (eventually_ge_atTop 6)]
    with X h hlog hx hslack q hq hqX P₀ P hl ho hu I b hi σ
  have hx' := zero_lt_one.trans_le hx
  rw [Real.rpow_neg hx'.le,← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hu
  have g := gap_full hq hqX hslack hl ho hu
  have hr : 1 ≤ X^(L/16) := Real.one_le_rpow hx (by positivity)
  have heq : (X^(L/16))^16 = X^L := by
    rw [← Real.rpow_mul_natCast hx'.le,show L/16 * (↑(16:ℕ) : ℝ) = L by norm_num]
  have hp := h g hr heq.le (hi.mono hlog) σ
  simp only [testSum_zero] at hp
  apply normalize hq
  refine hp.trans_eq ?_
  rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_sub hx',mul_assoc,
    show ε * (↑(32:ℕ) : ℝ)-L/16 = -κ by unfold ε; norm_num,
    sub_eq_add_neg 1 κ,Real.rpow_add hx',Real.rpow_one]

end Vaughan


end
end PrimeVariance
