module

public import PrimeVariance.StripMixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A reduction to the unweighted prime number theorem in short intervals -/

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

/-- The diagonal prior to taking a limit, with no arithmetic test remaining. -/
def stripRaw (φ ψ : ℝ → ℂ) (X Z : ℝ) :=
  ∑ n ∈ interval X Z, mangoldtWeight (sample (product φ ψ) X Z) n

theorem strip_raw (hf : BoundedVariationOn φ (Set.Icc 0 1)) (hΦ : Cutoff Φ 1)
    (hL : 0 < L) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z H P₀ P : ℝ}, Gap q X Z H P₀ P →
      X^L ≤ H → P*H ≤ Z / shortThreshold X Z → q%4 ≠ 2 → ∀ σ : Sign, ∀ I ⊆ band P₀ P,
      ‖average q σ (fun χ => primeSum φ X Z 1 χ * conj (testSum I sharp Φ X Z χ)) -
        (bandMass I : ℂ) * stripRaw φ Φ X Z‖ ≤ 2*Z := by
  let δ := (L/3-0)/199
  have hd : 0 < δ := by unfold δ; rw [sub_zero]; positivity
  filter_upwards [strip_average hf hΦ hL (by positivity : 0 < L/3),bounds_twice hd,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (radius (product φ Φ) 1)),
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

/-- Only the increments of ψ in the short interval are needed. This is
strictly local in the origin, without an estimate at the origin itself. -/
def ShortPNT : Prop :=
  ∀ (δ ε : ℝ), 0 < δ → 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ {Z : ℝ},
    X^(3/5+δ:ℝ) ≤ Z → Z ≤ X →
    ‖∑ n ∈ interval X Z, ((Λ n : ℂ)-1)‖ ≤ ε*Z

theorem ShortPNT.prefixes (hp : ShortPNT) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {Z : ℝ}, X^(3/5+δ:ℝ) ≤ Z → Z ≤ X →
      ∀ j ∈ interval X Z, ‖∑ n ∈ Ioc ⌊X⌋₊ j, ((Λ n : ℂ)-1)‖ ≤ ε*Z := by
  have hδ : 0 < δ/4 := by positivity
  filter_upwards [hp (δ/2) ε (half_pos hd) he,bounds_twice hδ,
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (4/ε)),
    eventually_ge_atTop (1:ℝ)] with X h hb ht hx Z hl hu j hj
  have hx' := zero_lt_one.trans_le hx
  have hz : 0 < Z := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hl',hu'⟩ := (mem_interval hx'.le hz.le j).mp hj
  have hh : (j:ℝ)-X ≤ Z := by linarith
  rcases le_or_gt (X^(3/5+δ/2:ℝ)) ((j:ℝ)-X) with h₁ | h₁
  · have hh' := h h₁ (hh.trans hu)
    rw [interval,add_sub_cancel,Nat.floor_natCast] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_left hh he.le)
  have hc : ((Ioc ⌊X⌋₊ j).card:ℝ) ≤ 2*X^(3/5+δ/2:ℝ) := by
    rw [Nat.card_Ioc,Nat.cast_sub (mem_Ioc.mp hj).1.le]
    linarith [Nat.lt_floor_add_one X,Real.one_le_rpow hx (by positivity : (0:ℝ) ≤ 3/5+δ/2)]
  calc
    _ ≤ ∑ _n ∈ Ioc ⌊X⌋₊ j, 2*X^(δ/4) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
      obtain ⟨h₁',h₂'⟩ := mem_Ioc.mp hn
      have hh₁ := hb.vonMangoldt_le (by omega : 0 < n)
        ((Nat.cast_le.mpr h₂').trans (by linarith : (j:ℝ) ≤ 2*X))
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,norm_one]
      linarith [hb.one]
    _ ≤ 2*X^(3/5+δ/2:ℝ)*(2*X^(δ/4)) := by rw [sum_const,nsmul_eq_mul]; gcongr
    _ = 4*X^(3/5+δ/2+δ/4:ℝ) := by rw [Real.rpow_add hx' (3/5+δ/2) (δ/4)]; ring
    _ ≤ ε*X^(δ/4)*X^(3/5+δ/2+δ/4:ℝ) := by
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp ht |>.trans_eq (mul_comm _ _))
        (by positivity)
    _ = ε*X^(3/5+δ:ℝ) := by
      rw [mul_assoc,← Real.rpow_add hx',show δ/4+(3/5+δ/2+δ/4) = 3/5+δ by ring]
    _ ≤ ε*Z := mul_le_mul_of_nonneg_left hl he.le



theorem ShortPNT.weighted (hp : ShortPNT) (hf : BoundedVariationOn φ (Set.Icc 0 1))
    (Φ : 𝓢(ℝ,ℂ)) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {Z : ℝ}, X^(3/5+δ:ℝ) ≤ Z → Z ≤ X →
      ‖stripRaw φ Φ X Z - Z * pairingIntegral φ Φ 1‖ ≤ ε*Z := by
  let C := radius (product φ Φ) 1
  have hc : 0 ≤ C := radius_nonneg _ _
  let η := ε/(8*(C+1))
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [hp.prefixes hd hη,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by positivity : (0:ℝ) < 3/5+δ)).eventually (eventually_ge_atTop (1/η))]
    with X h hx hx' Z hl hu
  have hz := (Real.one_le_rpow hx (by positivity : (0:ℝ) ≤ 3/5+δ)).trans hl
  have hg := short_grid hz hu
  have hf' := product_bv hf Φ
  have ht := hg.samples hf'
  have hr := hg.riemann le_rfl hf'
  rw [one_mul] at ht hr
  let G (n : ℕ) := (Λ n : ℂ) - 1
  have hh := ht.abel G (by positivity : 0 ≤ η*Z) (h hl hu)
  let A := ∑ n ∈ interval X Z, sample (product φ Φ) X Z n
  rw [← sub_add_sub_cancel _ A _]
  refine (norm_add_le _ _).trans ?_
  refine le_trans (b := η*Z*(2*C) + 4*C) (add_le_add ?_ hr) ?_
  · simpa only [A,interval,mangoldtWeight,G,sub_mul,one_mul,sum_sub_distrib,
      stripRaw,C] using hh
  have h₁ : 1 ≤ η*Z := by rw [mul_comm]; exact (div_le_iff₀ hη).mp (hx'.trans hl)
  have heq : ε = η * (8*(C+1)) := by unfold η; field_simp
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_right h₁ hc,h₁,hc]

theorem projected_strip (hf : BoundedVariationOn φ (Set.Icc 0 1))
    (hΦ : Cutoff Φ 1) (hlim : ‖stripRaw φ Φ X Z - Z * pairingIntegral φ Φ 1‖ ≤ η*Z)
    (hm : ‖average q σ (fun χ => primeSum φ X Z 1 χ *
      conj (testSum (band P₀ P) sharp Φ X Z χ)) -
        (bandMass (band P₀ P) : ℂ) * stripRaw φ Φ X Z‖ ≤ 2*Z)
    (hc : CostAt q σ X Z P₀ P Φ) :
    Z * (bandMass (band P₀ P) * (energyOn 1 φ - (energyOn 1 (φ - ⇑Φ) + 2*η)) - 5) ≤
      mean q σ (fun χ => ‖primeSum φ X Z 1 χ‖^2) := by
  let A := primeSum φ X Z 1 (q := q)
  let B := testSum (band P₀ P) sharp Φ X Z (q := q)
  let M := bandMass (band P₀ P)
  have he : ‖average q σ (fun χ => A χ * conj (B χ)) - (M:ℂ) * (Z * pairingIntegral φ Φ 1)‖ ≤
      2*Z + M*(η*Z) := by
    rw [← sub_add_sub_cancel _ ((M:ℂ) * stripRaw φ Φ X Z) _]
    refine (norm_add_le _ _).trans (add_le_add hm ?_)
    have hn : 0 ≤ M := bandMass_nonneg _
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left hlim hn
  have hp := project (A := A) (B := B) zero_le_one hf hΦ he hc
  exact le_trans (le_of_eq (by unfold M; ring)) hp

end Height

end
end PrimeVariance
