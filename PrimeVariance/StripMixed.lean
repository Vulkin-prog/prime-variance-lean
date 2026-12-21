module

public import PrimeVariance.StripStage
public import PrimeVariance.FamilyScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mixed estimate of Section 11 with explicit savings -/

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
open Exc Translate

theorem strip_stages (hf : BoundedVariationOn φ (Set.Icc 0 1)) (hΦ : Cutoff Φ 1)
    (he : 0 < ε) : ∀ᶠ X : ℝ in atTop, ∃ A, StripStage X A (X^ε) φ Φ := by
  obtain ⟨A,hA⟩ := variation_data hΦ
  let δ := min (ε/6) 1
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨B,hB,hb⟩ := divisor_bound hd
  have ht := tendsto_rpow_atTop he
  filter_upwards [eventually_ge_atTop (2:ℝ),bounds_twice he,window_eventually he,
    ht.eventually (eventually_ge_atTop 64),ht.eventually (eventually_ge_atTop (16*A)),
    ht.eventually (eventually_ge_atTop (448*B*A^2)),
    ht.eventually (eventually_ge_atTop (radius φ 1)),
    ht.eventually (eventually_ge_atTop (cutoffSize Φ))] with X hx h hw h₁ h₂ h₃ h₄ h₅
  refine ⟨A,h,⟨by linarith,h₁,h.log,h₂,δ,B,hd,min_le_right _ _,hB,hb,h₃,?_⟩,hw,hx,hf,h₄,hΦ,hA,h₅⟩
  have hx' : 0 < X := by linarith
  calc
    _ ≤ ((X^2)^3)^δ :=
      Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by positivity) (by nlinarith) 3) hd.le
    _ = X^(6*δ) := by
      rw [← pow_mul,← Real.rpow_natCast_mul hx'.le]
      norm_num
    _ ≤ X^ε := Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by linarith [show δ ≤ ε/6 from min_le_left _ _])


theorem strip_pairing (hf : BoundedVariationOn φ (Set.Icc 0 1)) (hΦ : Cutoff Φ 1)
    (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z H P₀ P : ℝ}, Gap q X Z H P₀ P →
      P*H ≤ Z / shortThreshold X Z → ∀ {R : ℝ}, 1 ≤ R → R^3 ≤ H →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P (X^ε) → ∀ σ : Sign,
      ‖(∑ χ ∈ family q σ, primeSum φ X Z 1 χ * conj (testSum I b Φ X Z χ)) -
        (family q σ).card * diagonal φ X Z 1 I b Φ‖ ≤ q * Z * ((X^ε)^196/R) := by
  have hw : Cutoff (conjugate Φ) 1 := fun t ht => hΦ t (fun h => ht (by simp [h]))
  filter_upwards [strip_stages hf hw he] with X hh q Z H P₀ P g hp R hr hu I b hi σ
  obtain ⟨A,h⟩ := hh
  rw [error_eq,one_mul]
  exact (h.finite g hr hu hp hi.conjugate σ).trans (finite_strip_cost g hr hu h.parts.budget.large)

/-- A convenient form for the sharp test and for subfamilies. -/
theorem strip_average (hf : BoundedVariationOn φ (Set.Icc 0 1)) (hΦ : Cutoff Φ 1)
    (hL : 0 < L) {κ : ℝ} (hk : κ < L/3) :
    let ε := (L/3-κ)/199
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z H P₀ P : ℝ}, Gap q X Z H P₀ P →
      X^L ≤ H → P*H ≤ Z / shortThreshold X Z → q%4 ≠ 2 →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P (X^ε) → ∀ σ : Sign,
      ‖average q σ (fun χ => primeSum φ X Z 1 χ * conj (testSum I b Φ X Z χ)) -
        diagonal φ X Z 1 I b Φ‖ ≤ Z * X^(-κ) := by
  intro ε
  have he : 0 < ε := div_pos (sub_pos.mpr hk) (by norm_num)
  filter_upwards [strip_pairing hf hΦ he,large_range he,eventually_ge_atTop (1:ℝ)]
    with X h hm hx q Z H P₀ P g hH hp h4 I b hi σ
  have hx' := g.Xpos
  have hz := g.Zpos
  have hlarge := hm g.q_large (g.below.trans g.height) h4 σ
  have hr : 1 ≤ X^(L/3) := Real.one_le_rpow hx (by positivity)
  have heq : (X^(L/3))^3 = X^L := by
    rw [← Real.rpow_mul_natCast hx'.le,show L/3 * (↑(3:ℕ) : ℝ) = L by norm_num]
  apply average_bound hlarge.pos
  refine (h g hp hr (heq.trans_le hH) hi σ).trans ?_
  calc
    _ ≤ (family q σ).card * (X^ε)^3 * Z * ((X^ε)^196/X^(L/3)) := by
      have := hlarge.le
      gcongr
    _ = (family q σ).card * (Z * ((X^ε)^199/X^(L/3))) := by ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_sub hx',
        show ε * (↑(199:ℕ) : ℝ)-L/3 = -κ by unfold ε; norm_num]

theorem threshold_cube (hx : 0 < X) (hz : 0 < Z) : X*Z ≤ shortThreshold X Z ^ 3 := by
  exact (cube_threshold_pow hx hz).symm.trans_le
    (pow_le_pow_left₀ (cubeThreshold_pos hx hz).le (le_max_right _ _) _)

/-- Equation on the mixed sum in §11. The coefficient sequence may be
supported on any subset of the band. -/
def DirectShortMixed (φ : ℝ → ℂ) (Φ : 𝓢(ℝ,ℂ)) (L κ : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z : ℝ}, 0 < q → (q:ℝ) ≤ Z → Z ≤ X →
    shortThreshold X Z ≤ q → q%4 ≠ 2 → ∀ {P₀ P : ℝ},
    Z/q * X^L ≤ P₀ → P₀ ≤ P → P ≤ (Z / shortThreshold X Z) * X^(-L) →
    ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P ((Real.log X)^3) → ∀ σ : Sign,
      ‖average q σ (fun χ => primeSum φ X Z 1 χ * conj (testSum I b Φ X Z χ)) -
        diagonal φ X Z 1 I b Φ‖ ≤ Z * X^(-κ)

theorem short_mixed (hf : BoundedVariationOn φ (Set.Icc 0 1)) (hΦ : Cutoff Φ 1)
    (hL : 0 < L) {κ : ℝ} (hk : κ < L/3) : DirectShortMixed φ Φ L κ := by
  have he : 0 < (L/3-κ)/199 := div_pos (sub_pos.mpr hk) (by norm_num)
  filter_upwards [strip_average hf hΦ hL hk,log_cube he,
    (tendsto_rpow_atTop hL).eventually (eventually_ge_atTop 6)]
    with X h hlog hslack q Z hq hqz hzx ht h4 P₀ P hl ho hu I b hi σ
  have hz := (Nat.cast_pos.mpr hq).trans_le hqz
  have hx := hz.trans_le hzx
  have ht' : 0 < shortThreshold X Z := (cubeThreshold_pos hx hz).trans_le (le_max_right _ _)
  rw [Real.rpow_neg hx.le,← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hu
  have hg := gap_short hq hqz hzx hslack ht' (threshold_cube hx hz) ht hl ho hu
  exact h hg le_rfl hu h4 (hi.mono hlog) σ

end Height


end
end PrimeVariance
