module

public import PrimeVariance.StripDiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The primitive parity lower bound assuming only the short prime number theorem -/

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

theorem strip_width (hz : 0 < Z) (q : ℕ) :
    width q Z (Z / shortThreshold X Z) = Real.log (q / shortThreshold X Z) := by
  unfold width
  rw [div_div_div_comm,div_self hz.ne',one_div,inv_div]

theorem strip_admissible (hd : 0 < δ) (hx : 1 ≤ X) (hq : 0 < q)
    (hl : shortThreshold X Z * X^δ ≤ (q:ℝ)) (hqz : (q:ℝ) ≤ Z) (hzx : Z ≤ X) :
    Admissible q X Z (Z / shortThreshold X Z) δ := by
  have hz := (Nat.cast_pos.mpr hq).trans_le hqz
  have hx' := zero_lt_one.trans_le hx
  have ht := (cubeThreshold_pos hx' hz).trans_le (le_max_right (X^(3/5:ℝ)) _)
  have ht' : 0 < shortThreshold X Z := ht
  have hh : shortThreshold X Z ≤ q :=
    (le_mul_of_one_le_right ht'.le (Real.one_le_rpow hx hd.le)).trans hl
  refine ⟨hq,hqz,hzx,by positivity,?_,?_⟩
  · rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    calc
      _ = X*Z*Z := by ring
      _ ≤ shortThreshold X Z^3*Z := mul_le_mul_of_nonneg_right (threshold_cube hx' hz) hz.le
      _ = shortThreshold X Z * Z * shortThreshold X Z^2 := by ring
      _ ≤ _ := by gcongr
  · rw [strip_width hz q]
    have he := (le_div_iff₀ ht').mpr ((mul_comm _ _).trans_le hl)
    simpa only [Real.log_rpow hx'] using Real.log_le_log (by positivity) he

theorem strip_length (hx : 0 < X) (hl : shortThreshold X Z * X^δ ≤ (q:ℝ))
    (hqz : (q:ℝ) ≤ Z) : X^(3/5+δ:ℝ) ≤ Z := by
  rw [Real.rpow_add hx]
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans (hl.trans hqz)

theorem ShortPNT.primitive (hp : ShortPNT) (hf : BoundedVariationOn φ (Set.Icc 0 1))
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z : ℝ}, 0 < q →
      shortThreshold X Z * X^δ ≤ (q:ℝ) → (q:ℝ) ≤ Z → Z ≤ X → q%4 ≠ 2 → ∀ σ,
      Z*(energyOn 1 φ*Real.log (q / shortThreshold X Z) - ε * Real.log X) ≤
        mean q σ (fun χ => ‖primeSum φ X Z 1 χ‖^2) := by
  obtain ⟨L,hL,hgap,hw⟩ := choose_width hd he (energyOn_nonneg 1 φ)
  obtain ⟨Φ,hΦ,_,he'⟩ := approximate_cutoff zero_lt_one hf (show 0 < ε/16 by positivity)
  have hh : energyOn 1 (φ - ⇑Φ) + 2*(ε/32) ≤ ε/8 := by linarith
  filter_upwards [hw,cost_translated (δ := δ) hL hΦ,strip_raw hf hΦ hL,
    hp.weighted hf Φ hd (show 0 < ε/32 by positivity),eventually_ge_atTop (1:ℝ)]
    with X hw hc hm hp' hx q Z hq hl hqz hzx h4 σ
  have g := strip_admissible hd hx hq hl hqz hzx
  have hg := g.gap hgap hw.1
  have hx' := g.Xpos
  have ha := hm hg le_rfl (by rw [div_mul_cancel₀ _ (by positivity)]) h4 σ _ (Subset.refl _)
  have hz := (show (1:ℝ) ≤ q by exact_mod_cast hq).trans hqz
  rw [← strip_width g.Zpos q]
  exact (mul_le_mul_of_nonneg_left (hw.2 g _ hh) g.Zpos.le).trans
    (projected_strip hf hΦ (hp' (strip_length hx' hl hqz) hzx) ha
      (hc (short_grid hz hzx) g h4 σ))

end Height


end
end PrimeVariance
