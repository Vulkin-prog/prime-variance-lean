module

public import ProofNotes.LocalSignal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The mixed estimate with a uniform bound on variation

The choice of weight may follow the choice of conductor, height and grid.
As in the moving-interval extension, the input is UniformTwists. -/

open Finset Filter ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Mixed Vaughan

variable {J L : ℝ} {Φ : 𝓢(ℝ,ℂ)}

theorem uniform_pairing (h : UniformTwists)
    (hΦ : Cutoff Φ J) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {a : ℝ → ℂ}, BoundedVariationOn a (Set.Icc 0 J) →
      Mixed.radius a J ≤ variationCap → ∀ {q : ℕ} {x Z H P₀ P : ℝ}, Grid x Z J (2*X) → Gap q X Z H P₀ P →
      ∀ {I : Finset ℕ} {b : ℕ → ℂ}, Support I b P₀ P (X^(ε/15)) → ∀ σ : Sign,
      ‖(∑ χ ∈ family q σ, primeSum a x Z J χ * conj (testSum I b Φ x Z χ)) -
        (family q σ).card * diagonal a x Z J I b Φ‖ ≤ q * Z * (X^ε/H) := by
  have hw : Cutoff (Smooth.conjugate Φ) J := fun t ht =>
    hΦ t (fun h => ht (by simp [h]))
  let W := Smooth.conjugate Φ
  have hw' : 0 ≤ cutoffSize W := size_nonneg _
  have hd : 0 < ε/15 := by positivity
  have ht := tendsto_rpow_atTop hd
  filter_upwards [h _ hd, bounds_twice hd, ht.eventually (eventually_ge_atTop 10),
    ht.eventually (eventually_ge_atTop (variationCap)),
    ht.eventually (eventually_ge_atTop (cutoffSize W)),
    ht.eventually (eventually_ge_atTop (5*variationCap*cutoffSize W))]
    with X hp hb h₀ hfK hwK hk a hf hu q x Z H P₀ P g ha I b hI σ
  have hx := ha.Xpos
  have : NeZero q := ⟨ha.pos.ne'⟩
  have hi : 5*Mixed.radius a J*cutoffSize W ≤ X^(ε/15) :=
    (mul_le_mul_of_nonneg_right (by linarith : 5*Mixed.radius a J ≤ 5*variationCap) hw').trans hk
  have hs := g.scheme (ha.height.trans (by linarith)) hb ha.below hf hw (hu.trans hfK) hwK hi
  rw [error_eq]
  apply (finite_mixed σ hs hI.conjugate (zero_lt_one.trans_le ha.P₀ge) ha.width ha.upper
    (hp.prefixes g.within)).trans
  apply (ha.cost h₀).trans_eq
  rw [← Real.rpow_mul_natCast hx.le,show ε/15 * (↑(15 : ℕ) : ℝ) = ε by norm_num]

theorem uniform_main (h : UniformTwists) (hJ : 1 ≤ J)
    (hΦ : Cutoff Φ J) (hL : 0 < L) :
    ∀ᶠ X : ℝ in atTop, ∀ {f : ℝ → ℂ}, BoundedVariationOn f (Set.Icc 0 J) →
      (∀ t, ‖f t‖ ≤ 4) → Mixed.radius f J ≤ variationCap →
      ∀ {q : ℕ} {x Z H P₀ P : ℝ}, Grid x Z J (2*X) →
      Gap q X Z H P₀ P → X^L ≤ H → q % 4 ≠ 2 → ∀ σ : Sign, ∀ I ⊆ band P₀ P,
      ‖average q σ (fun χ => primeSum f x Z J χ * conj (testSum I sharp Φ x Z χ)) -
        (bandMass I : ℂ) * (Z * pairingIntegral f Φ J)‖ ≤ 2*Z := by
  obtain ⟨B,hB⟩ := product_cap J Φ
  let δ := L/2/15
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [uniform_pairing h hΦ (half_pos hL),h δ hd, bounds_twice hd, large_range hd,
    power_gap hL,(tendsto_rpow_atTop hd).eventually (eventually_ge_atTop B),
    eventually_ge_atTop (1:ℝ)] with X he hp hk hm hs hr hx f hf hf' hf'' q x Z H P₀ P g ha hgap h4 σ I hI
  have hprod := (hB hf hf' hf'').trans hr
  have hq := ha.below.trans ha.height
  have h₁ := hm ha.q_large hq h4 σ
  have hu := hs.2.trans hgap
  have hs₀ := ha.sharp hk
  have hsI : Support I sharp P₀ P (X^δ) :=
    ⟨fun l hl => hs₀.sqfree l (hI hl), fun l hl => hs₀.lower l (hI hl),
      fun l hl => hs₀.upper l (hI hl), fun l hl => hs₀.coeff l (hI hl)⟩
  have hmI : bandMass I ≤ X^δ :=
    le_trans (sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => by positivity)) (ha.mass_le hk)
  have ht := he hf hf'' g ha hsI σ
  let T := diagonal f x Z J I sharp Φ
  rw [← sub_add_sub_cancel _ T _,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact h₁.normalize hk.pos.le ha.Zpos.le ha.Hpos (by positivity) hu _ _ ht
  · have hb := hp.nonneg
    have ht' : 10*(X^δ)^3 ≤ H :=
      (mul_le_mul_of_nonneg_right hs.1 (by positivity : 0 ≤ (X^δ)^3)).trans
        ((mul_comm _ _).le.trans hu)
    apply (g.signal hJ hk (zero_le_one.trans ha.Pge) ha.upper hb
      (fun _ hj => hp.trivial hk.scale hj) hf hprod hsI.within hsI.sqfree).trans
    exact ha.signal_cost hk.one ht' hx hmI (radius_nonneg _ _) hprod

end
end PrimeVariance.Unweighted
