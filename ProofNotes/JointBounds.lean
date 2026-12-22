module

public import ProofNotes.CountTwists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint lower bounds for the whole tail and for individual moduli -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Exceptions
@[expose] public section

open Mixed Vaughan Mixed.Exc Unweighted

variable {X Q P δ ε b ν u v r a B : ℝ} {q : ℕ} {f : ℝ → ℂ}

/-- The same modulus supports both parity signs and the full variance, for
one fixed weight f as well as the three conventions for primes. The width
is the logarithm of a ratio, before subtracting the error. -/
def joint (f : ℝ → ℂ) (q : ℕ) [NeZero q] (X u ε : ℝ) : Prop :=
  triple q X (u - ε*Real.log X) ∧
  Strong q (primeSum f 0 X 2) (X*(energyOn 2 f * u - ε*Real.log X))

theorem relax [NeZero q] (hx : 1 ≤ X) {a b : ℝ} (h : joint f q X u a)
    (h₁ : v-b*Real.log X ≤ u-a*Real.log X)
    (h₂ : energyOn 2 f*v-b*Real.log X ≤ energyOn 2 f*u-a*Real.log X) :
    joint f q X v b := by
  have hn := zero_le_one.trans hx
  have hl := Real.log_nonneg hx
  have hm := mul_le_mul_of_nonneg_left h₁ hn
  have hf := mul_le_mul_of_nonneg_left h₂ hn
  have hc := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₁ hl) (div_nonneg hn hl)
  obtain ⟨⟨hψ,hθ,hπ,hp⟩,hg,hw⟩ := h
  refine ⟨⟨hm.trans hψ,hm.trans hθ,hc.trans hπ,?_⟩,hf.trans hg,?_⟩
  · intro h4 σ
    obtain ⟨hs,ht,hr⟩ := hp h4 σ
    exact ⟨hm.trans hs,hm.trans ht,hc.trans hr⟩
  · exact fun h4 σ => hf.trans (hw h4 σ)

theorem smaller_width [NeZero q] (hx : 1 ≤ X) (hu : v ≤ u) (h : joint f q X u ε) :
    joint f q X v ε :=
  relax hx h (sub_le_sub hu le_rfl) (sub_le_sub
    (mul_le_mul_of_nonneg_left hu (energyOn_nonneg 2 f)) le_rfl)

theorem individual (hf : BoundedVariationOn f (Set.Icc 0 2)) (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q], X^(2/3+δ) ≤ (q:ℝ) → (q:ℝ) ≤ X →
      joint f q X (Real.log ((q:ℝ)^(3/2:ℝ)/X)) ε := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Vaughan.lifted (by norm_num) le_rfl hf hd he,
    Vaughan.initial_lower (by norm_num) le_rfl hf hd he,
    Vaughan.lifted le_rfl (by norm_num) one_bv hd (half_pos he),
    Vaughan.initial_lower le_rfl (by norm_num) one_bv hd (half_pos he),
    clipped_lower hd (half_pos he),clipped_lifted hd (half_pos he),move_to_counts he]
    with X hx hfl hfp hψl hψp hcp hcl hm q hq h₁ h₂
  have g := full_admissible hd hx h₁ h₂
  rw [← full_width g.pos g.Xpos]
  refine ⟨hm g.width_le ⟨?_,?_⟩ ⟨hcl g,?_⟩,hfl g,hfp g⟩
  · have hh := hψl g
    rw [one_energy, one_mul, show primeSum (fun _ => 1) 0 X 1 (q := q) = A X from
      funext (one_prime X)] at hh
    exact hh
  · intro h4 σ
    simpa only [one_energy,one_mul,one_prime] using hψp g h4 σ
  · intro h4 σ
    simpa only [one_energy,one_mul] using hcp g h4 σ

theorem zero_bound (f : ℝ → ℂ) (q : ℕ) [NeZero q] (X : ℝ) :
    joint f q X 0 0 := by
  simp only [joint,triple,Strong,sub_zero,mul_zero,zero_mul,zero_div,
    V,variance,varianceAt,countVariance,liftedMass,mean]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · positivity
  · positivity
  · positivity
  · intro _ σ
    exact ⟨by positivity,by positivity,by positivity⟩
  · positivity
  · intro _ σ
    positivity

theorem together (h : UniformTwists) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hd : 0 < δ) (he : 0 < ε) (hn : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Exc.Scales X Q P δ →
      ∃ E : Finset ℕ, Count E X Q P ν ∧
        ∀ {q : ℕ} [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
          joint f q X (Real.log (P*Q/X)) ε := by
  filter_upwards [twisted_three h hd he (half_pos hn),Exc.weighted h hf hd he (half_pos hn),
    (tendsto_rpow_atTop (half_pos hn)).eventually (eventually_ge_atTop 2)]
    with X ht hf' hx Q P s
  obtain ⟨D,hD,hd'⟩ := ht s
  obtain ⟨E,hE,he'⟩ := hf' s
  refine ⟨D ∪ E,Count.union s hx hD hE,?_⟩
  intro q hq h₁ h₂ ho
  obtain ⟨h₃,h₄⟩ := not_or.mp (mt mem_union.mpr ho)
  exact ⟨hd' h₁ h₂ h₃,he' h₁ h₂ h₄⟩

end
end PrimeVariance.Exceptions
