module

public import PrimeVariance.OptimalSize
public import PrimeVariance.DirectMixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An explicit saving in the direct form of Proposition 8.1 -/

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

def saving (θ ν : ℝ) := min (θ/640) (ν/912)

theorem saving_pos (ht : 0 < θ) (hn : 0 < ν) : 0 < saving θ ν := by
  unfold saving
  positivity

theorem dyadic_regime (hs : Exc.Scales X Q P δ) (ht : θ ≤ δ)
    (hx : 128 ≤ X^saving θ ν) (h₁ : X/Q * X^θ ≤ P₀) (h₂ : P₀ ≤ P) :
    Regime X ((X^saving θ ν)^40) Q P₀ P := by
  have hx' := hs.Xpos
  have hg : (saving θ ν * 40)*16 ≤ θ := by
    linarith only [show saving θ ν ≤ θ/640 from min_le_left _ _]
  have hk : 64 ≤ (X^saving θ ν)^40 :=
    le_trans (by linarith : 64 ≤ X^saving θ ν) (le_self_pow₀ (by linarith) (by decide))
  rw [← Real.rpow_mul_natCast hx'.le,Nat.cast_ofNat] at hk ⊢
  exact hs.regime ht hg hk h₁ h₂

theorem save_count (hx : 1 ≤ X) (hp : 1 ≤ P) (hk : 128 ≤ X^saving θ ν)
    (hw : W₀ ≤ 2*best X P) {D : Finset ℕ}
    (h : (D.card:ℝ) ≤ (X^saving θ ν)^911*W₀) :
    DirectCount D X P ν := by
  have hX := zero_lt_one.trans_le hx
  have hP := best_one hx hp
  have he : saving θ ν * (↑(912:ℕ) : ℝ) ≤ ν := by
    push_cast
    linarith only [show saving θ ν ≤ ν/912 from min_le_right _ _]
  unfold DirectCount
  calc
    _ ≤ _ := h
    _ ≤ (X^saving θ ν)^911 * (X^saving θ ν * best X P) := by
      exact mul_le_mul_of_nonneg_left (hw.trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (by positivity)
    _ = (X^saving θ ν)^912 * best X P := by rw [← mul_assoc,← pow_succ]
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hX.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx he) (by positivity)

theorem bounds_twice_sixteen (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, Bounds ((2*X)^16) (X^ε) := by
  have ht := tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2)
  filter_upwards [ht.eventually (bounds_sixteen (half_pos he)),eventually_ge_atTop (2:ℝ)]
    with X h hX
  change Bounds ((X*2)^16) ((X*2)^(ε/2)) at h
  rw [mul_comm X] at h
  have hx : 0 < X := by linarith
  apply h.mono
  apply (Real.rpow_le_rpow (by positivity) (show 2*X ≤ X^2 by nlinarith) (half_pos he).le).trans_eq
  rw [← Real.rpow_natCast_mul hx.le,show (↑(2:ℕ) : ℝ)*(ε/2) = ε by norm_num; ring]

theorem direct_raw (hf : BoundedVariationOn F₀ (Set.Icc 0 2))
    (hΦ : Cutoff Φ 2) (ht : 0 < θ) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {δ Q P : ℝ}, θ ≤ δ → Exc.Scales X Q P δ →
      ∀ {P₀ : ℝ}, X/Q * X^θ ≤ P₀ → P₀ ≤ P →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P (X^saving θ ν) →
      ∃ E : Finset ℕ, DirectCount E X P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → ∀ σ,
          ‖(∑ χ ∈ family q σ, primeSum F₀ 0 X 2 χ * conj (test I b Φ X χ)) -
            (family q σ).card * diagonal F₀ 0 X 2 I b Φ‖ ≤ q*(X/X^saving θ ν) := by
  have hk := saving_pos ht hn
  have hw : Cutoff (Smooth.conjugate Φ) 2 := fun t h' =>
    hΦ t (fun h'' => h' (by simp [h'']))
  obtain ⟨C,hC⟩ := smooth_size (Smooth.conjugate Φ)
  have he := tendsto_rpow_atTop hk
  filter_upwards [stages (by norm_num) le_rfl hf hw hk,bounds_twice_sixteen hk,
    he.eventually (eventually_ge_atTop (4*Mixed.radius F₀ 2*C)),
    he.eventually (eventually_ge_atTop 128),eventually_ge_atTop 2]
    with X h hb hr hx hX δ Q P hd s P₀ h₁ h₂ I b hi
  obtain ⟨A,hA⟩ := h
  have hp := zero_le_one.trans s.Pone
  have hP : P ≤ √X :=
    (le_mul_of_one_le_right hp (Real.one_le_rpow s.height s.margin.le)).trans s.cap
  have hu : P^2 ≤ 2*X := (pow_le_pow_left₀ hp hP 2).trans (by rw [Real.sq_sqrt s.Xpos.le]; linarith)
  obtain ⟨W,hW,hw'⟩ := optimal hX hx hb hA.control s.Pone hu
  have ob : Setup X P₀ P Q A (X^saving θ ν) W I (fun i => conj (b i)) F₀ (Smooth.conjugate Φ) :=
    ⟨hA,⟨C,hC,hr⟩,hx,dyadic_regime s hd hx h₁ h₂,hi.conjugate,hW⟩
  obtain ⟨E,hE,hq⟩ := Sift.finite_tail ob
  exact ⟨E,save_count s.height s.Pone hx hw' hE,hq⟩


/-- Proposition 8.1, with an explicit positive saving and the direct
piecewise-linear exception exponent. One common set works for all q ≥ Q
up to X and for both signs. -/
theorem proposition_8_1 (hf : BoundedVariationOn F₀ (Set.Icc 0 2))
    (hΦ : Cutoff Φ 2) (ht : 0 < θ) (hn : 0 < ν) :
    0 < saving θ ν ∧
    ∀ᶠ X : ℝ in atTop, ∀ {δ Q P : ℝ}, θ ≤ δ → Exc.Scales X Q P δ →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b (X/Q * X^θ) P ((Real.log X)^3) →
      ∃ E : Finset ℕ, DirectCount E X P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → ∀ σ,
          ‖(∑ χ ∈ family q σ, primeSum F₀ 0 X 2 χ * conj (test I b Φ X χ)) / q -
            (((family q σ).card : ℂ) / q) * diagonal F₀ 0 X 2 I b Φ‖ ≤ X ^ (1-saving θ ν) := by
  refine ⟨saving_pos ht hn,?_⟩
  filter_upwards [direct_raw hf hΦ ht hn,log_cube (saving_pos ht hn)]
    with X hu hl δ Q P hd s I b hI
  obtain ⟨E,hE,hm⟩ := hu hd s le_rfl (s.ordered hd) (hI.mono hl)
  refine ⟨E,hE,?_⟩
  intro q hq hqX hqE σ
  rw [Real.rpow_sub s.Xpos,Real.rpow_one]
  exact normalize (Nat.cast_pos.mp (s.Qpos.trans_le hq)) (hm hq hqX hqE σ)

end Sift

end
end PrimeVariance
