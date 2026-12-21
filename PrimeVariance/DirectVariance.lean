module

public import PrimeVariance.DirectPrimitive
public import PrimeVariance.NearThreshold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Direct proofs of Theorem 1.3 and Corollary 1.4 -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Sift

open Mixed Exc
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G δ ε η ξ θ β a₀ b₀ x y z : ℝ}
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

theorem DirectCount.multiples {D : Finset ℕ} (h : DirectCount D X P ρ)
    (hx : 1 ≤ X) (hp : 1 ≤ P) (hν : ρ+η ≤ ν) : DirectCount (badMultiples D (X^η)) X P ν := by
  have hx' := zero_lt_one.trans_le hx
  have hs := best_one hx hp
  unfold DirectCount at *
  apply (badMultiples_card _ (by positivity : 0 ≤ X^η)).trans
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ X^η)).trans ?_
  rw [← mul_assoc,← Real.rpow_add hx',add_comm η]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx hν) (by positivity)

theorem direct_weighted (hf : BoundedVariationOn F₀ (Set.Icc 0 2))
    (hd : 0 < δ) (he : 0 < ε) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, DirectCount E X P ν ∧
        ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          Strong q (primeSum F₀ 0 X 2) (X*(energyOn 2 F₀ * Real.log (P*Q/X) - ε*Real.log X)) := by
  have hA := energyOn_nonneg 2 F₀
  obtain ⟨γ,κ,_,hhl,hha,hκ,hκ₁,hκ₂⟩ := transfer_powers (lt_min hd hn) he hA
  have hg : 0 < γ := by linarith
  have hl : 2*γ ≤ δ := by linarith [le_min_iff.mp hhl |>.1]
  have hi : ν/3 + γ ≤ ν := by linarith [le_min_iff.mp hhl |>.2]
  have ha : γ * energyOn 2 F₀ ≤ ε/4 := by linarith [mul_nonneg hg.le hA]
  filter_upwards [eventually_gt_atTop (1:ℝ),bounds_twice hκ,bounds_range hκ,
    (tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop (Mixed.radius F₀ 2)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2*energyOn 2 F₀ + 4)/(ε/2))),
    direct_primitive hf (half_pos hd) (show 0 < ε/4 by positivity)
      (show 0 < ν/3 by positivity)]
    with X hx hb hb' hK hlog hp Q P s
  obtain ⟨D,hD,hm⟩ := hp (s.descend hg.le hl)
  refine ⟨badMultiples D (X^γ),hD.multiples hx.le s.Pone hi,?_⟩
  have g := full_grid hx.le
  have ht := (div_le_iff₀ (by positivity)).mp hlog
  intro q hq hu ho
  exact transfer_at s hx he hA hg hl ha hκ₁ (by linarith) (by linarith) hb hb'.log
    g.within (a := sample F₀ 0 X) (fun n hn' => ((g.samples hf).sup n hn').trans hK) hm hq hu ho

/-- Theorem 1.3 for all q between Q and X. One exceptional set suffices
for the unweighted and weighted variances and both primitive families. -/
theorem theorem_1_3 (hf : BoundedVariationOn F₀ (Set.Icc 0 2))
    (hd : 0 < δ) (he : 0 < ε) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, DirectCount E X P ν ∧
        ∀ {q : ℕ}, ∀ [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          X*(Real.log (P*Q/X) - ε*Real.log X) ≤ V q X ∧
          Strong q (primeSum F₀ 0 X 2) (X*(energyOn 2 F₀ * Real.log (P*Q/X) - ε*Real.log X)) := by
  filter_upwards [direct_weighted hf hd he (half_pos hn),direct_weighted unitCut_bv hd he (half_pos hn),
    (tendsto_rpow_atTop (half_pos hn)).eventually (eventually_ge_atTop 2)]
    with X hw hu hx Q P s
  obtain ⟨D,hD,hd'⟩ := hu s
  obtain ⟨E,hE,he'⟩ := hw s
  refine ⟨D ∪ E,hD.union hE s.height s.Pone hx,?_⟩
  intro q hq₀ hq huq ho
  have ho' := not_or.mp (mt mem_union.mpr ho)
  have hv := (hd' hq huq ho'.1).1
  rw [unitCut_energy,one_mul,unitCut_lifted s.Xpos] at hv
  exact ⟨hv,he' hq huq ho'.2⟩


/-- With c = η/2 the exponent can be taken to be the larger of
1/6 + 4η and 2/15 + 8η, plus an arbitrary positive loss. -/
theorem near_direct (hh : 0 < η) (hu : η ≤ 1/30) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ) ≤ X^(max (1/6+4*η) (2/15+8*η)+ν) ∧
      ∀ {q : ℕ}, ∀ [NeZero q], X^(2/3-η) ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
        η/2*X*Real.log X ≤ V q X := by
  filter_upwards [theorem_1_3 unitCut_bv hh (half_pos hh) hn,eventually_gt_atTop (1:ℝ)]
    with X hs hx
  have hx' := zero_lt_one.trans hx
  obtain ⟨E,hE,hq⟩ := hs (power_scales hx.le hh (by linarith))
  refine ⟨E,?_,?_⟩
  · have hh' : linearPower (1/3+2*η) = max (1/6+4*η) (2/15+8*η) := by
      unfold linearPower
      congr 1 <;> ring
    rw [← hh']
    exact hE.improved hx (by positivity) (by linarith) le_rfl
  intro q hq₀ hl hu' ho
  have ht := (hq hl hu' ho).1
  rw [power_width hx'] at ht
  exact le_trans (le_of_eq (by ring)) ht

/-- The exception exponent of Corollary 1.4 with explicit choices. -/
theorem corollary_1_4 (hξ : 0 < ξ) : Near (1/6+ξ) := by
  let η := min (ξ/5) (min ((ξ+1/30)/9) (1/30))
  have hh : 0 < η := by unfold η; positivity
  have h₁ : η ≤ ξ/5 := min_le_left _ _
  have h₂ : η ≤ (ξ+1/30)/9 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : η ≤ 1/30 := (min_le_right _ _).trans (min_le_right _ _)
  have he : max (1/6+4*η) (2/15+8*η)+η ≤ 1/6+ξ := by
    rw [← max_add_add_right]
    exact max_le (by linarith) (by linarith)
  refine ⟨η,η/2,hh,half_pos hh,?_⟩
  filter_upwards [near_direct hh h₃ hh, eventually_ge_atTop (1:ℝ)] with X hs hx
  obtain ⟨E,hE,hq⟩ := hs
  exact ⟨E,hE.trans (Real.rpow_le_rpow_of_exponent_le hx he),hq⟩

end Sift

end
end PrimeVariance
