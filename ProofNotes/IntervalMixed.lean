module

public import ProofNotes.IntervalSlack
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A direct power saving for every supported sequence on the wider band -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.IntervalPair
@[expose] public section

open Mixed Vaughan Sift Height
open scoped Moebius SchwartzMap FourierTransform
variable {ι κ : Type*} {F : Finset ι} {G₀ : Finset κ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V W₀ E Δ z x y u v δ ε θ ν : ℝ}
variable {q a d e i j k l m n p r t₀ u₀ h₀ J : ℕ} {s I : Finset ℕ}
variable {f b : ℕ → ℂ} {F₀ : ℝ → ℂ} {Φ W : 𝓢(ℝ,ℂ)} {c σ : Sign}
variable {ω : ι → ℕ → ℂ} {w : ι → ℝ} {a₁ a₂ a₃ : ι → ℂ}
variable {G₁ G₂ G₃ : List Factor} {p₁ p₂ p₃ : Factor}
variable {A₀ B₀ C₀ : ArithmeticFunction ℝ}
open Smooth Exc Translate
variable {χ : DC q} {t₁ o N₀ s₀ l₀ v₀ p₀ : ℕ} {k₀ : ℤ} {φ ψ : ℝ → ℂ}
variable {η ξ ρ α β γ : ℝ}
open MeasureTheory

/-- The extension of the mixed estimate does not require the prime number
theorem. The loss of powers is the same as in the original path. -/
def ExtendedMixed (φ : ℝ → ℂ) (Φ : 𝓢(ℝ,ℂ)) (δ L κ : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z : ℝ}, 0 < q → (q:ℝ) ≤ Z → Z ≤ X →
    entry X Z * X^δ ≤ q → q%4 ≠ 2 → ∀ {P₀ P : ℝ},
    Z/q * X^L ≤ P₀ → P₀ ≤ P → P ≤ endpoint X Z q * X^(-L) →
    ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P ((Real.log X)^3) → ∀ σ : Sign,
      ‖average q σ (fun χ => primeSum φ X Z 1 χ * conj (testSum I b Φ X Z χ)) -
        diagonal φ X Z 1 I b Φ‖ ≤ Z * X^(-κ)

theorem extended_mixed (hf : BoundedVariationOn φ (Set.Icc 0 1)) (hΦ : Cutoff Φ 1)
    (hL : 0 < L) (hd : 2*L ≤ δ) {κ : ℝ} (hk : κ < L/3) : ExtendedMixed φ Φ δ L κ := by
  have he : 0 < (L/3-κ)/199 := div_pos (sub_pos.mpr hk) (by norm_num)
  filter_upwards [room_average hf hΦ hL hk,log_cube he,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hL).eventually (eventually_ge_atTop 6)]
    with X h hlog hx hslack q Z hq hqz hzx ht h4 P₀ P hl ho hu I b hi σ
  have hq' := Nat.cast_pos (α:=ℝ) |>.mpr hq
  have hz := hq'.trans_le hqz
  have hx' := hz.trans_le hzx
  rw [Real.rpow_neg hx'.le,← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hu
  have hp := ((mul_pos (div_pos hz hq') (Real.rpow_pos_of_pos hx' L)).trans_le hl).trans_le ho
  have hg : Gap q X Z (X^L) P₀ P :=
    ⟨hq,hqz,hzx,hslack,hl,ho,
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) hx'.le).trans
        (endpoint_sq hx' hz hq')⟩
  exact h hg le_rfl (room_at_power hx hg hL hd ht hu) h4 (hi.mono hlog) σ

theorem extended_raw (hf : BoundedVariationOn φ (Set.Icc 0 1)) (hΦ : Cutoff Φ 1)
    (hL : 0 < L) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z H P₀ P : ℝ}, Gap q X Z H P₀ P →
      X^L ≤ H → Room X Z q (X^(L/3)) P → q%4 ≠ 2 → ∀ σ : Sign, ∀ I ⊆ band P₀ P,
      ‖average q σ (fun χ => primeSum φ X Z 1 χ * conj (testSum I sharp Φ X Z χ)) -
        (bandMass I : ℂ) * stripRaw φ Φ X Z‖ ≤ 2*Z := by
  let δ := (L/3-0)/199
  have hd : 0 < δ := by unfold δ; rw [sub_zero]; positivity
  filter_upwards [room_average hf hΦ hL (by positivity : 0 < L/3),bounds_twice hd,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (radius (Mixed.product φ Φ) 1)),
    eventually_ge_atTop (1:ℝ)] with X he hk hr hx q Z H P₀ P g ha hp h4 σ I hI
  have hx' := g.Xpos
  have hz : 1 ≤ Z := (show (1:ℝ) ≤ q by exact_mod_cast g.pos).trans g.below
  have hs₀ := g.sharp hk
  have hs : Support I sharp P₀ P (X^δ) :=
    ⟨fun l hl => hs₀.sqfree l (hI hl), fun l hl => hs₀.lower l (hI hl),
      fun l hl => hs₀.upper l (hI hl), fun l hl => hs₀.coeff l (hI hl)⟩
  have hb : 2*P*(X^δ)^2 ≤ Z := by
    have hh : 2*(X^δ)^2 ≤ H := by
      calc
        _ ≤ X^δ*(X^δ)^2 := mul_le_mul_of_nonneg_right hk.two (sq_nonneg _)
        _ = X^(δ*(3:ℕ)) := by rw [Real.rpow_mul_natCast hx'.le]; ring
        _ ≤ X^L := Real.rpow_le_rpow_of_exponent_le hx (by unfold δ; push_cast; linarith)
        _ ≤ _ := ha
    rw [mul_comm 2 P,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hh (zero_le_one.trans g.Pge)).trans g.upper_length
  have hg := short_grid hz g.height
  have ht := he g ha hp h4 hs σ
  rw [neg_zero,Real.rpow_zero,mul_one] at ht
  rw [← sub_add_sub_cancel _ (diagonal φ X Z 1 I sharp Φ) _,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ht ?_)
  have hf' := hg.samples (product_bv hf Φ)
  rw [diagonal_eq,one_mul]
  refine (arithmetic_signal hk (by simpa only [one_mul] using hg.within : Within (interval X Z) (2*X))
    (zero_le_one.trans g.Pge) g.upper hs.within hs.sqfree ?_).trans hb
  intro n hn
  exact (hf'.sup n (by rwa [one_mul])).trans hr

end
end PrimeVariance.IntervalPair
