module

public import ProofNotes.CountWindows
public import PrimeVariance.Tradeoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous exceptional sets for the three conventions for primes

The same set works for ψ, θ and the ordinary counts. It covers the whole
tail even when the lower endpoint lies below the two-thirds threshold. -/

open Finset Filter ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Topology
noncomputable section
namespace PrimeVariance.Unweighted
@[expose] public section

open Mixed Vaughan

variable {ξ δ ε η : ℝ}

open Mixed.Exc Sift
variable {c ν : ℝ}

/-- The two logarithmically weighted estimates and the estimate for the actual
counts at the corresponding scale, in classes and in the two parity families. -/
def triple (q : ℕ) [NeZero q] (X M : ℝ) : Prop :=
  X * M ≤ V q X ∧
  X * M ≤ variance q (primes X) logWeight ∧
  X/Real.log X * (M/Real.log X) ≤ countVariance q X ∧
  (q%4 ≠ 2 → ∀ σ,
    X * M ≤ mean q σ (fun χ => ‖A X χ‖^2) ∧
    X * M ≤ mean q σ (fun χ => ‖twist (primes X) logWeight χ‖^2) ∧
    X/Real.log X * (M/Real.log X) ≤ mean q σ (fun χ => ‖∑ p ∈ primes X, χ p‖^2))

/-- A common perturbation estimate in classes and in primitive families. -/
theorem move_to_counts (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q] {U : ℝ}, U ≤ Real.log X →
      Strong q (A X) (X*(U-ε/2*Real.log X)) →
      Strong q (primeSum (clipped X) 0 X 1) (X*(U-ε/2*Real.log X)) →
      triple q X (U-ε*Real.log X) := by
  obtain ⟨C,_,hb⟩ := uniform_errors
  filter_upwards [mass_stability C he,eventually_gt_atTop (1:ℝ)] with X hs hx q hq U hu h₁ h₂
  have ht := hs hu (card_nonprincipal q) (fun χ _ => (hb hx χ).1) h₁.1
  have hc := hs hu (card_nonprincipal q) (fun χ _ => (hb hx χ).2) h₂.1
  have hp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have heq : (U-ε*Real.log X)/Real.log X = U/Real.log X - ε := by
    rw [sub_div,mul_div_cancel_right₀ _ hl.ne']
  have hm : X*(U-ε*Real.log X) ≤ X*(U-ε/2*Real.log X) := by
    apply mul_le_mul_of_nonneg_left _ hp.le
    nlinarith
  rw [scaled_mass] at hc
  rw [triple,heq,← variance_eq_count,parseval,parseval,V_eq]
  refine ⟨hm.trans h₁.1,ht,remove_scale hx hc,?_⟩
  intro h4 σ
  have h₃ := hs hu (F := family q σ) le_rfl (fun χ _ => (hb hx χ).1) (h₁.2 h4 σ)
  have h₄ := hs hu (F := family q σ) le_rfl (fun χ _ => (hb hx χ).2) (h₂.2 h4 σ)
  rw [scaled_mass] at h₄
  have hc' := remove_scale hx h₄
  refine ⟨hm.trans (h₁.2 h4 σ),h₃,?_⟩
  simpa only [mass,mean,twist,ones,Complex.ofReal_one,one_mul] using hc'

/-- The direct count in 1.3, both estimates holding for the same set. -/
theorem three_conventions (hd : 0 < δ) (he : 0 < ε) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, DirectCount E X P ν ∧
        ∀ {q : ℕ} [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          triple q X (Real.log (P*Q/X)-ε*Real.log X) := by
  filter_upwards [direct_weighted unitCut_bv hd (half_pos he) (half_pos hn),
    gated_strong hd (half_pos he) (half_pos hn),move_to_counts he,
    (tendsto_rpow_atTop (half_pos hn)).eventually (eventually_ge_atTop 2)]
    with X h₁ h₂ hm hx Q P s
  obtain ⟨D,hD,hd'⟩ := h₁ s
  obtain ⟨E,hE,he'⟩ := h₂ s
  refine ⟨D ∪ E,hD.union hE s.height s.Pone hx,?_⟩
  intro q hq₀ hq hu ho
  have ho' := not_or.mp (mt mem_union.mpr ho)
  have ht := hd' hq hu ho'.1
  have eq : (primeSum unitCut 0 X 2 (q := q)) = A X := funext (unitCut_prime s.Xpos)
  rw [unitCut_energy,one_mul,eq] at ht
  have hc := he' hq hu ho'.2
  rw [one_mul] at hc
  exact hm s.log_le ht hc

/-- The prescribed coefficient in the count version of Corollary 1.4.
Both log-weighted sums get the same c on their own scale. -/
theorem prescribed (hh : 0 ≤ η) (hc : 0 < c) (hs : η+c < 1/6) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ) ≤ X^(Tradeoff.directRate (η+c)+ν) ∧
      ∀ {q : ℕ} [NeZero q], X^(2/3-η) ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
        c * X / Real.log X ≤ countVariance q X ∧ triple q X (c*Real.log X) := by
  obtain ⟨δ,hd,hg,hd'⟩ := Tradeoff.choose hs hn
  filter_upwards [three_conventions hd hd hd,eventually_gt_atTop (1:ℝ)] with X h hx
  obtain ⟨E,hE,hq⟩ := h (Tradeoff.scales hx.le hh hc hd hg)
  refine ⟨E,Tradeoff.direct_count hx hh hc hd hd' hE,?_⟩
  intro q hq₀ hl hu ho
  have ht := hq hl hu ho
  have hp := zero_lt_one.trans hx
  have heq : Real.log (X^(1/3+(η+c)+δ)*X^(2/3-η)/X) - δ*Real.log X = c*Real.log X := by
    apply mul_left_cancel₀ hp.ne'
    rw [Tradeoff.width hp]
    ring
  rw [heq] at ht
  have he := ht.2.2.1
  rw [mul_div_cancel_right₀ _ (Real.log_pos hx).ne',mul_comm,← mul_div_assoc] at he
  exact ⟨he,ht⟩

/-- A positive proportion of the natural scale survives below two thirds,
with at most X^(1/6+ξ) exceptions, for the unweighted counts. -/
theorem below_two_thirds (hξ : 0 < ξ) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∃ E : Finset ℕ,
      (E.card:ℝ) ≤ X^(1/6+ξ) ∧
      ∀ {q : ℕ} [NeZero q], X^(2/3-η) ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
        c * X / Real.log X ≤ countVariance q X ∧ triple q X (c*Real.log X) := by
  let η := min (ξ/16) (1/24)
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 1/24 := min_le_right _ _
  have he'' : η ≤ ξ/16 := min_le_left _ _
  have hr : Tradeoff.directRate (η+η) + ξ/2 ≤ 1/6+ξ := by
    refine le_trans (add_le_add (min_le_right _ _) le_rfl) ?_
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith)
  refine ⟨η,η,he,he,?_⟩
  filter_upwards [prescribed he.le he (by linarith) (half_pos hξ),
    eventually_ge_atTop (1:ℝ)] with X h hx
  obtain ⟨E,hE,hq⟩ := h
  exact ⟨E,hE.trans (Real.rpow_le_rpow_of_exponent_le hx hr),hq⟩

end
end PrimeVariance.Unweighted
