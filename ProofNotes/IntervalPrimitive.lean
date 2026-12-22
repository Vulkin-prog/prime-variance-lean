module

public import ProofNotes.IntervalMixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Full gain in the variance on each primitive parity -/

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

def amount (q : ℕ) (X Z : ℝ) := width q Z (endpoint X Z q)

theorem gain_log (hx : 1 ≤ X) (hq : 0 < q) (hqz : (q:ℝ) ≤ Z) (hzx : Z ≤ X)
    (ht : entry X Z ≤ q) :
    Real.log (q/shortThreshold X Z) + Real.log X / 60 ≤ amount q X Z := by
  have hq' := Nat.cast_pos (α:=ℝ) |>.mpr hq
  have hz := hq'.trans_le hqz
  have hx' := hz.trans_le hzx
  have h₀ : 0 < shortThreshold X Z :=
    (cubeThreshold_pos hx' hz).trans_le (le_max_right _ _)
  have he := endpoint_gain hx hz hzx ht
  have hh := Real.log_le_log (by positivity : 0 < ((Z/shortThreshold X Z)*X^(1/60:ℝ))/(Z/q))
    (div_le_div_of_nonneg_right he (by positivity))
  rw [mul_div_right_comm,Real.log_mul (by positivity) (by positivity),Real.log_rpow hx',
    ← width,strip_width hz q] at hh
  exact (le_of_eq (by ring)).trans hh

theorem extended_admissible (hd : 0 < δ) (hx : 1 ≤ X) (hq : 0 < q)
    (hl : entry X Z * X^δ ≤ (q:ℝ)) (hqz : (q:ℝ) ≤ Z) (hzx : Z ≤ X) :
    Admissible q X Z (endpoint X Z q) δ := by
  have hq' := Nat.cast_pos (α:=ℝ) |>.mpr hq
  have hz := hq'.trans_le hqz
  have hx' := hz.trans_le hzx
  have h₀ : 0 < shortThreshold X Z :=
    (cubeThreshold_pos hx' hz).trans_le (le_max_right _ _)
  have he := entry_dominates hx hz hzx
  have hq₀ := (le_mul_of_one_le_right (h₀.le.trans he) (Real.one_le_rpow hx hd.le)).trans hl
  have g := strip_admissible hd hx hq
    ((mul_le_mul_of_nonneg_right he (by positivity)).trans hl) hqz hzx
  have hh := g.wide
  rw [strip_width hz q] at hh
  refine ⟨hq,hqz,hzx,endpoint_pos hx' hz hq',endpoint_sq hx' hz hq',?_⟩
  exact hh.trans ((le_add_of_nonneg_right (by have := Real.log_nonneg hx; positivity :
    0 ≤ Real.log X / 60)).trans (gain_log hx hq hqz hzx hq₀))

theorem extended_primitive (hp : ShortPNT) (hf : BoundedVariationOn φ (Set.Icc 0 1))
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z : ℝ}, 0 < q →
      entry X Z * X^δ ≤ (q:ℝ) → (q:ℝ) ≤ Z → Z ≤ X → q%4 ≠ 2 → ∀ σ,
      Z*(energyOn 1 φ*amount q X Z - ε * Real.log X) ≤
        mean q σ (fun χ => ‖primeSum φ X Z 1 χ‖^2) := by
  obtain ⟨L,hL,hgap,hw⟩ := choose_width hd he (energyOn_nonneg 1 φ)
  obtain ⟨Φ,hΦ,_,he'⟩ := approximate_cutoff zero_lt_one hf (show 0 < ε/16 by positivity)
  have hh : energyOn 1 (φ - ⇑Φ) + 2*(ε/32) ≤ ε/8 := by linarith
  filter_upwards [hw,cost_translated (δ := δ) hL hΦ,extended_raw hf hΦ hL,
    hp.weighted hf Φ hd (show 0 < ε/32 by positivity),eventually_ge_atTop (1:ℝ)]
    with X hw hc hm hp' hx q Z hq hl hqz hzx h4 σ
  have g := extended_admissible hd hx hq hl hqz hzx
  have hg := g.gap hgap hw.1
  have hx' := g.Xpos
  have hr := room_at_power hx hg hL hgap hl (by rw [div_mul_cancel₀ _ (by positivity)])
  have ha := hm hg le_rfl hr h4 σ _ (Subset.refl _)
  have hz := (show (1:ℝ) ≤ q by exact_mod_cast hq).trans hqz
  have hth := (mul_le_mul_of_nonneg_right (entry_dominates hx g.Zpos hzx)
    (by positivity : 0 ≤ X^δ)).trans hl
  exact (mul_le_mul_of_nonneg_left (hw.2 g _ hh) g.Zpos.le).trans
    (projected_strip hf hΦ (hp' (strip_length hx' hth hqz) hzx) ha
      (hc (short_grid hz hzx) g h4 σ))

end
end PrimeVariance.IntervalPair
