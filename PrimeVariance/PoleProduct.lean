module

public import PrimeVariance.PoleLimit
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sum over the bijections between the two families of frequencies -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}
variable {σ τ : Equiv.Perm (Fin k)}

abbrev Points (k : ℕ) := Fin k → Freq
abbrev Box (k : ℕ) := Points k × Points k

def bundle (A : Freq → ℂ) (V : Box k) :=
  (∏ i, A (V.1 i)) * conj (∏ i, A (V.2 i))

def rearrange (σ : Equiv.Perm (Fin k)) : (Box k) ≃ᵐ Box k :=
  (MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.piCongrLeft (fun _ => Freq) σ)

theorem rearrange_preserving (σ : Equiv.Perm (Fin k)) : MeasurePreserving (rearrange σ) :=
  (MeasurePreserving.id (volume : Measure (Points k))).prod
    (volume_measurePreserving_piCongrLeft (fun _ => Freq) σ)

@[simp] theorem rearrange_left (σ : Equiv.Perm (Fin k)) (V : Box k) :
    (rearrange σ V).1 = V.1 := rfl

@[simp] theorem rearrange_right (σ : Equiv.Perm (Fin k)) (V : Box k) (i : Fin k) :
    (rearrange σ V).2 (σ i) = V.2 i :=
  MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Freq) σ V.2 i

def poles (H : ℝ) (σ : Equiv.Perm (Fin k)) (V : Box k) :=
  ∏ i, pole H (V.1 i) (V.2 (σ i))

def allPoles (H : ℝ) (V : Box k) := ∑ σ, poles H σ V

def pairBlock (H L : ℝ) (w W : 𝓢(ℝ, ℂ)) (σ : Equiv.Perm (Fin k)) (V : Box k) :=
  bundle (spectral H L w W) V * poles H σ V

def splitBox (k : ℕ) : (Fin k → Freq × Freq) ≃ᵐ Box k :=
  MeasurableEquiv.arrowProdEquivProdArrow Freq Freq (Fin k)

theorem split_preserving (k : ℕ) : MeasurePreserving (splitBox k) :=
  volume_measurePreserving_arrowProdEquivProdArrow Freq Freq (Fin k)

theorem bundle_pairs (A : Freq → ℂ) (σ : Equiv.Perm (Fin k)) (V : Box k) :
    bundle A (rearrange σ V) = ∏ i, (A (V.1 i) * conj (A (V.2 i))) := by
  rw [bundle,prod_mul_distrib,← map_prod,← Equiv.prod_comp σ
    (fun i => A ((rearrange σ V).2 i))]
  simp

theorem block_pairs (H L : ℝ) (w W : 𝓢(ℝ, ℂ)) (σ : Equiv.Perm (Fin k))
    (p : Fin k → Freq × Freq) :
    pairBlock H L w W σ (rearrange σ (splitBox k p)) =
      ∏ i, (spectral H L w W (p i).1 * conj (spectral H L w W (p i).2) *
        pole H (p i).1 (p i).2) := by
  rw [pairBlock,bundle_pairs,poles,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [rearrange_left,rearrange_right]
  rfl

theorem pairBlock_int (hh : 2 ≤ H) (hw : HasCompactSupport (⇑w)) (W : 𝓢(ℝ, ℂ)) (L : ℝ)
    (σ : Equiv.Perm (Fin k)) : Integrable (pairBlock H L w W σ) := by
  rw [← (rearrange_preserving σ).integrable_comp_emb (rearrange σ).measurableEmbedding,
    ← (split_preserving k).integrable_comp_emb (splitBox k).measurableEmbedding]
  simp only [Function.comp_def,block_pairs]
  exact Integrable.fintype_prod (f := fun (_ : Fin k) (p : Freq × Freq) =>
    spectral H L w W p.1 * conj (spectral H L w W p.2) * pole H p.1 p.2)
    (μ := fun _ => volume) (fun _ => pole_int hh hw W L)

theorem pairBlock_integral (hh : 2 ≤ H) (hL : 0 ≤ L) (hw : HasCompactSupport (⇑w))
    (hw' : ∀ t ≤ 0, w t = 0) (W : 𝓢(ℝ, ℂ)) (σ : Equiv.Perm (Fin k)) :
    (∫ V, pairBlock H L w W σ V) = (↑(H*poleMass H w W) : ℂ)^k := by
  rw [← (rearrange_preserving σ).integral_comp',← (split_preserving k).integral_comp']
  simp_rw [block_pairs]
  rw [integral_fintype_prod_volume_eq_prod (fun (_ : Fin k) (p : Freq × Freq) =>
    spectral H L w W p.1 * conj (spectral H L w W p.2) * pole H p.1 p.2)]
  simp only [one_pair hh hL hw hw',prod_const,card_univ,Fintype.card_fin]

theorem allPoles_eq (H L : ℝ) (w W : 𝓢(ℝ, ℂ)) (V : Box k) :
    bundle (spectral H L w W) V * allPoles H V = ∑ σ, pairBlock H L w W σ V := by
  simp only [pairBlock,allPoles,mul_sum]

theorem allPoles_int (hh : 2 ≤ H) (hw : HasCompactSupport (⇑w)) (W : 𝓢(ℝ, ℂ)) (L : ℝ) (k : ℕ) :
    Integrable fun V : Box k => bundle (spectral H L w W) V * allPoles H V := by
  simp_rw [allPoles_eq]
  exact integrable_finsetSum _ (fun σ _ => pairBlock_int hh hw W L σ)

theorem allPoles_integral (hh : 2 ≤ H) (hL : 0 ≤ L) (hw : HasCompactSupport (⇑w))
    (hw' : ∀ t ≤ 0, w t = 0) (W : 𝓢(ℝ, ℂ)) (k : ℕ) :
    (∫ V : Box k, bundle (spectral H L w W) V * allPoles H V) =
      k.factorial * (↑(H*poleMass H w W) : ℂ)^k := by
  simp_rw [allPoles_eq]
  rw [integral_finsetSum _ (fun σ _ => pairBlock_int hh hw W L σ)]
  simp only [pairBlock_integral hh hL hw hw',sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_perm,Fintype.card_fin]


/-- The sum of the paired poles alone has the claimed Gaussian main term. -/
theorem poles_limit (hw : HasCompactSupport (⇑w)) (hw' : ∀ t ≤ 0, w t = 0)
    (hΦ : ∀ t ≤ 0, Φ t = 0) (σ : Sign) (k : ℕ) {l : ℝ → ℝ} (hl : ∀ᶠ H : ℝ in atTop, 0 ≤ l H) :
    Tendsto (fun H => (∫ V : Box k, bundle (spectral H (l H) w (Smooth.G σ Φ)) V *
      allPoles H V) / (H:ℂ)^k) atTop
      (𝓝 ((k.factorial:ℂ) * (↑(Smooth.energy w * Smooth.energy Φ) : ℂ)^k)) := by
  have ht := ((poleMass_G hw' hΦ σ).ofReal.pow k).const_mul (k.factorial:ℂ)
  apply ht.congr'
  filter_upwards [hl,eventually_ge_atTop (2:ℝ)] with H hL hh
  have hp : 0 < H := by linarith
  rw [allPoles_integral hh hL hw hw',Complex.ofReal_mul,mul_pow]
  field_simp

end Gaussian

end
end PrimeVariance
