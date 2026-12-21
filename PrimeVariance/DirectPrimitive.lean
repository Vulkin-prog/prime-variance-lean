module

public import PrimeVariance.DirectExceptional
public import PrimeVariance.DirectLower
public import PrimeVariance.ExceptionalLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exceptional primitive families via the ordinary prime number theorem -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Sift

open Mixed Exc
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}
variable {v₁ τ ρ ν ℓ₀ α : ℝ} {Λ₀ : ℕ → ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {κ : Type*} {G₀ : Finset κ}

open Vaughan
variable {C₀ D₀ : ArithmeticFunction ℝ}
variable {N₀ u₀ t₀ s₀ h₀ l₀ : ℕ} {U₀ : Finset ℕ} {Q : ℝ} {F₀ : ℝ → ℂ}
variable {z₀ z₁ z₂ : ∀ i : ℕ, DC (i*a) → ℂ}

open Translate

theorem direct_signal (hf : BoundedVariationOn F₀ (Set.Icc 0 2))
    (Φ : 𝓢(ℝ, ℂ)) : ∀ᶠ X : ℝ in atTop, ∀ {P₀ P : ℝ}, 0 ≤ P → P ≤ √X →
      ‖diagonal F₀ 0 X 2 (band P₀ P) sharp Φ -
        (bandMass (band P₀ P) : ℂ) * Vaughan.raw F₀ Φ X 2‖ ≤ X := by
  let L : ℝ := 1/2/2/15
  have hk : 0 < L := by unfold L; norm_num
  filter_upwards [bounds_twice hk,power_gap (by norm_num : (0:ℝ) < 1/2),
    (tendsto_rpow_atTop hk).eventually (eventually_ge_atTop (Mixed.radius (Mixed.product F₀ Φ) 2)),
    eventually_ge_atTop (1:ℝ)] with X hb he hr hx P₀ P hp hP
  have hx' := zero_lt_one.trans_le hx
  have hh : P ≤ 2*X := hP.trans ((Real.sqrt_le_iff.mpr ⟨hx'.le,by nlinarith⟩).trans (by linarith))
  have hi : Support (band P₀ P) sharp P₀ P (X^L) := Support.bandSharp hb hp hh
  have hs : 10*(X^L)^3 ≤ √X := by
    rw [Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_right he.1 (by positivity : 0 ≤ (X^L)^3)).trans
      ((mul_comm _ _).le.trans he.2)
  have hg := full_grid hx
  have ht := hg.samples (product_bv hf Φ)
  rw [diagonal_eq]
  refine (arithmetic_signal hb hg.within hp hh hi.within hi.sqfree
    (fun _ hn => (ht.sup _ hn).trans hr)).trans ?_
  simpa only [zero_mul,add_zero] using
    scale_cost hx hb.one hP hs hb.pos.le (le_refl 0) hb.pos.le

theorem direct_average (hf : BoundedVariationOn F₀ (Set.Icc 0 2))
    (hΦ : Cutoff Φ 2) (ht : 0 < θ) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {δ Q P : ℝ}, θ ≤ δ → Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, DirectCount E X P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → q % 4 ≠ 2 → ∀ σ,
          ‖average q σ (fun χ => primeSum F₀ 0 X 2 χ *
            conj (testSum (band (X/Q*X^θ) P) sharp Φ 0 X χ)) -
            (bandMass (band (X/Q*X^θ) P) : ℂ) * Vaughan.raw F₀ Φ X 2‖ ≤ 2*X := by
  have hk := saving_pos ht hn
  filter_upwards [direct_raw hf hΦ ht hn,direct_signal hf Φ,
    large_range (show 0 < saving θ ν/4 by positivity),bounds_range hk]
    with X hr hs hl hb δ Q P hd s
  have hx := s.Xpos
  have hp := zero_le_one.trans s.Pone
  have hP : P ≤ √X :=
    (le_mul_of_one_le_right hp (Real.one_le_rpow s.height s.margin.le)).trans s.cap
  obtain ⟨E,he,hE⟩ := hr hd s le_rfl (s.ordered hd)
    (Support.bandSharp hb hp (s.P_le_Q.trans s.stop))
  refine ⟨E,he,?_⟩
  intro q hQ hu ho h4 σ
  have hm := hl (s.sqrt.trans hQ) hu h4 σ
  have hu' : (X^(saving θ ν/4))^3 * 1 ≤ X^saving θ ν := by
    rw [mul_one,← Real.rpow_mul_natCast hx.le]
    apply Real.rpow_le_rpow_of_exponent_le s.height
    push_cast
    linarith
  let T := diagonal F₀ 0 X 2 (band (X/Q*X^θ) P) sharp Φ
  rw [← sub_add_sub_cancel _ T _,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hs hp hP))
  simp only [testSum_zero]
  apply hm.normalize (by positivity) hx.le (by positivity) (by norm_num) hu'
  rw [mul_assoc, ← mul_div_assoc, mul_one]
  exact hE hQ hu ho σ

theorem direct_primitive (hf : BoundedVariationOn F₀ (Set.Icc 0 2))
    (hd : 0 < δ) (he : 0 < ε) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, DirectCount E X P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → q % 4 ≠ 2 → ∀ σ,
          X*(energyOn 2 F₀ * Real.log (P*Q/X) - ε*Real.log X) ≤
            mean q σ (fun χ => ‖primeSum F₀ 0 X 2 χ‖^2) := by
  obtain ⟨θ,ht,htd,hw⟩ := Exc.choose hd he (energyOn_nonneg 2 F₀)
  obtain ⟨Φ,hΦ,_,he'⟩ := approximate_cutoff (by norm_num : (0:ℝ) < 2) hf
    (show 0 < ε/16 by positivity)
  have hh : energyOn 2 (F₀ - ⇑Φ) + 2*(ε/32) ≤ ε/8 := by linarith
  filter_upwards [hw,direct_average hf hΦ ht hn,Exc.cost hΦ ht,
    raw_limit (by norm_num) le_rfl hf Φ (show 0 < ε/32 by positivity)]
    with X hw hm hc hp Q P s
  obtain ⟨E,hE,hm'⟩ := hm htd s
  refine ⟨E,hE,?_⟩
  intro q hq hu ho h4 σ
  exact (mul_le_mul_of_nonneg_left (hw s _ hh) s.Xpos.le).trans
    (projected (by norm_num) hf hΦ hp (hm' hq hu ho h4 σ) (hc htd s hq hu h4 σ))

end Sift


end
end PrimeVariance
