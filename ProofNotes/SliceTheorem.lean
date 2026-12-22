module

public import ProofNotes.SliceTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Proposition 8.1 from the slice estimates of Section 9 -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.DensityProof
@[expose] public section

open Mixed Exc Vaughan Sift
open scoped Moebius SchwartzMap FourierTransform
variable {X Q K S T A B D M R W₀ P P₀ L H z x y u v τ β η δ ε θ ν : ℝ}
variable {s I U : Finset ℕ} {a d e i j k l m n q r t₀ u₀ h₀ : ℕ}
variable {f b : ℕ → ℂ} {F₀ : ℝ → ℂ} {Φ : 𝓢(ℝ,ℂ)}

/-- The subpower slice input. One common system at each X majorizes
all the prefixes. The number of slices may depend on X. -/
def HasSlices : Prop :=
  ∀ z : ℝ, 0 < z → ∀ᶠ X : ℝ in atTop, Nonempty (Slices X (X^z))

def loss (θ ν : ℝ) := saving θ (min (ν/2) (912/10000))

theorem loss_pos (ht : 0 < θ) (hn : 0 < ν) : 0 < loss θ ν :=
  saving_pos ht (lt_min (half_pos hn) (by norm_num))

theorem loss_small (θ ν : ℝ) : loss θ ν ≤ 1/10000 := by
  refine (min_le_right _ _).trans ?_
  linarith only [min_le_right (ν/2) (912/10000)]

theorem final_count (hv : 0 ≤ ν) (hx : 1 ≤ X) :
    (X^loss θ ν)^920 * allowance X v τ (loss θ ν) ≤ X^(exponent v τ + ν) := by
  have hp := zero_lt_one.trans_le hx
  unfold allowance
  rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
  apply Real.rpow_le_rpow_of_exponent_le hx
  push_cast
  have h : loss θ ν ≤ min (ν/2) (912/10000)/912 := min_le_right _ _
  have hn := min_le_left (ν/2) (912/10000)
  linarith

/-- The second count of Proposition 8.1, derived by counting the
conductors of the low slices before applying density. Quality for the
background setup comes from the ordinary large sieve with W = P.
The savings in the new exceptional set come from the slice bounds. -/
theorem density_from_slices (hc : HasSlices) (hf : BoundedVariationOn F₀ (Set.Icc 0 2))
    (hΦ : Cutoff Φ 2) (ht : 0 < θ) (hn : 0 < ν) :
    0 < loss θ ν ∧
    ∀ᶠ X : ℝ in atTop, ∀ {δ Q P v τ : ℝ}, θ ≤ δ → Exc.Scales X Q P δ →
      1/3 ≤ v → v ≤ 2/5 → P ≤ X^v → TauEq v τ →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b (X/Q * X^θ) P ((Real.log X)^3) →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ X^(exponent v τ + ν) ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E → ∀ σ,
          ‖(∑ χ ∈ family q σ, primeSum F₀ 0 X 2 χ * conj (test I b Φ X χ)) / q -
            (((family q σ).card : ℂ) / q) * diagonal F₀ 0 X 2 I b Φ‖ ≤ X ^ (1-loss θ ν) := by
  have hk := loss_pos ht hn
  refine ⟨hk,?_⟩
  have hw : Cutoff (Smooth.conjugate Φ) 2 := fun t h' =>
    hΦ t (fun h'' => h' (by simp [h'']))
  obtain ⟨C,hC⟩ := smooth_size (Smooth.conjugate Φ)
  have he := tendsto_rpow_atTop hk
  filter_upwards [stages (by norm_num) le_rfl hf hw hk,hc _ hk,log_cube hk,
    he.eventually (eventually_ge_atTop (4*Mixed.radius F₀ 2*C)),
    he.eventually (eventually_ge_atTop 128),eventually_ge_atTop 4]
    with X h hs hl hr hx hX δ Q P v τ hd s hv hu hp hτ I b hi
  obtain ⟨A,hA⟩ := h
  obtain ⟨c⟩ := hs
  have hm := zero_le_one.trans s.Pone
  have hP : P ≤ √X :=
    (le_mul_of_one_le_right hm (Real.one_le_rpow s.height s.margin.le)).trans s.cap
  have hc' : P^2 ≤ 2*X := (pow_le_pow_left₀ hm hP 2).trans (by rw [Real.sq_sqrt s.Xpos.le]; linarith)
  have hW := quality_sieve hA.control.scale hx hA.control s.Pone hc'
  have ob : Setup X (X/Q * X^θ) P Q A (X^loss θ ν) P I (fun i => conj (b i)) F₀
      (Smooth.conjugate Φ) := ⟨hA,⟨C,hC,hr⟩,hx,dyadic_regime s hd hx le_rfl (s.ordered hd),
        (hi.mono hl).conjugate,hW⟩
  have pr : Parameters X (X^loss θ ν) P v τ (loss θ ν) :=
    ⟨hX,hx,rfl,hk,loss_small _ _,s.Pone,hp,hv,hu,hτ,hA.control⟩
  obtain ⟨E,hE,hq⟩ := slice_tail c pr s.sqrt ob
  refine ⟨E,hE.trans (final_count hn.le s.height),?_⟩
  intro q hqQ hqX hqE σ
  rw [Real.rpow_sub s.Xpos,Real.rpow_one]
  exact normalize (Nat.cast_pos.mp (s.Qpos.trans_le hqQ)) (hq hqQ hqX hqE σ)
end
end PrimeVariance.DensityProof
