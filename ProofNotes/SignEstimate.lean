module

public import ProofNotes.SignGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Second moment asymptotics at a fixed modulus for both sorts of parity families -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.AtOne
@[expose] public section

open Mixed Fractional Unweighted
variable {q d k n : ℕ} {σ : Sign} {X Y K H T R L C M D E b c a u v t y Z ρ η δ ε κ : ℝ}
variable {f : ℝ → ℂ}

open Endpoints Pairs
variable {x B : ℝ} {S : Finset ℕ} {m : ℕ} {w : ℕ → ℝ} {z : ℕ → ℂ}

variable {F : Finset (DC q)}

/-- The extra conductor restriction is imposed only on the primitive families.
The half-mass normalization omits at most the principal character. -/
def selection (q : ℕ) (Z ρ : ℝ) (F : Finset (DC q)) (M : ℝ) : Prop :=
  ∃ σ, (F = part q σ ∧ M = halfMass q) ∨ (F = family q σ ∧ M = F.card ∧
    q%4 ≠ 2 ∧ Z*Endpoints.multiplicity q ≤ q*(Real.log Z)^(1-ρ))

theorem selected_size (hd : 0 < ρ) :
    ∀ᶠ Z : ℝ in atTop, ∀ {q : ℕ} [NeZero q], 2 < q →
      Z ≤ q*(Real.log Z)^(1-ρ) → ∀ {F : Finset (DC q)} {M}, selection q Z ρ F M →
      0 < M ∧ (F.card:ℝ) ≤ M := by
  filter_upwards [large_moduli hd] with Z hp q hq hq' hl F M hF
  obtain ⟨σ,⟨rfl,rfl⟩|⟨rfl,rfl,h4,_⟩⟩ := hF
  · exact ⟨half_pos' q,part_card q hq' σ⟩
  · exact ⟨Nat.cast_pos.mpr (hp hl h4 σ),le_rfl⟩

theorem single_cost (hd : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ {q : ℕ} [NeZero q], Z ≤ q*(Real.log Z)^(1-ρ) → (q:ℝ) ≤ Z →
      Z*(1+Real.log (Real.log Z)) ≤ ε*halfMass q*Real.log Z := by
  let a := ρ/2
  have ha : 0 < a := half_pos hd
  filter_upwards [totient_saving ha zero_lt_one,
    Real.tendsto_log_atTop.eventually (Endpoints.log_cost ha (half_pos he)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop (1:ℝ)]
    with Z hi hl hL hz q hq hs hu
  have h₁ := hi hu
  rw [one_mul,div_le_iff₀ (totient_pos _)] at h₁
  have h₂ := Real.log_pos hz
  have h₃ := Real.log_nonneg hL
  calc
    _ ≤ (Real.log Z)^a * q.totient * (Real.log Z)^(1-ρ) * (ε/2 * (Real.log Z)^a) :=
      mul_le_mul (hs.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))) hl
        (by positivity) (by positivity)
    _ = _ := by
      have hh : (Real.log Z)^a * (Real.log Z)^(1-ρ) * (Real.log Z)^a = Real.log Z := by
        rw [← Real.rpow_add h₂,← Real.rpow_add h₂, show a+(1-ρ)+a = 1 by unfold a; ring,
          Real.rpow_one]
      unfold halfMass
      linarith only [congrArg (fun t => ε*t*q.totient) hh]

def experiment (f : ℝ → ℂ) (w : ℕ → ℝ) (x Z : ℝ) (q : ℕ) :=
  evalSum (interval x Z) (modulate w (sample f x Z)) (q := q)

def accuracy (f : ℝ → ℂ) (x Z ρ ε : ℝ) :=
  ∀ {w}, PrimeWeights x Z w → ∀ {q : ℕ} [NeZero q], 2 < q →
    Z ≤ q*(Real.log Z)^(1-ρ) → (q:ℝ) ≤ Z → ∀ {F : Finset (DC q)} {M}, selection q Z ρ F M →
      let H := Z*Real.log (x+Z)
      |(∑ χ ∈ F, ‖experiment f w x Z q χ‖^2) - M*(H*energyOn 1 f)| ≤ M*(ε*H)

theorem signed_at_top (hf : BoundedVariationOn f (Set.Icc 0 1)) (hd : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ Z : ℝ in atTop, ∀ {x : ℝ}, Window x Z →
      agreement f x Z ρ (ε/2) → accuracy f x Z ρ ε := by
  obtain ⟨C,hC,h⟩ := sign_comparison
  let B := radius f 1
  let η := ε/2/(B^2*C+1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [h,single_cost hd hη,selected_size hd,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with Z ht hc hs hL x t ha w hw q hq hq' hl hu F M hF
  have hp := (hs hq' hl hF).1
  have hz := zero_lt_one.trans t.lt
  have hH := Real.log_pos t.end_lt
  let H := Z*Real.log (x+Z)
  have hH' : 0 < H := by unfold H; positivity
  let g := experiment f w x Z q
  obtain ⟨hg,hp'⟩ := ha hw q hu
  dsimp only
  obtain ⟨σ,⟨rfl,rfl⟩|⟨rfl,rfl,h4,hm⟩⟩ := hF
  · have h₀ := ht t hw.bound (modulate_bound hw (t.sample_le hf)) q hq' hu σ
    have h₁ := hc hl hu
    have h₂ : ε/2 = η*(B^2*C+1) := by unfold η; rw [div_mul_cancel₀ _ (by positivity)]
    have h₃ : B^2 * C * Z^2 * (1+Real.log (Real.log Z)) ≤ halfMass q * (ε/2*H) := by
      calc
        _ ≤ B^2*C*Z*(η*halfMass q*Real.log Z) := by
          rw [show B^2*C*Z^2*(1+Real.log (Real.log Z)) =
            B^2*C*Z*(Z*(1+Real.log (Real.log Z))) by ring]
          gcongr
        _ ≤ halfMass q * (ε/2*(Z*Real.log Z)) := by
          rw [h₂]
          have h₄ := Real.log_pos t.lt
          linarith only [show 0 ≤ halfMass q*η*Z*Real.log Z by positivity]
        _ ≤ _ := by
          unfold H
          have := t.start
          gcongr
          linarith
    apply (abs_sub_le _ (halfMass q * liftedMass q g) _).trans
    rw [← mul_sub,abs_mul,abs_of_pos hp]
    exact (add_le_add (h₀.trans h₃) (mul_le_mul_of_nonneg_left (hg hl) hp.le)).trans_eq (by
      unfold H; ring)
  · have h₁ := hp' hm h4 σ
    rw [mean,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp] at h₁
    apply h₁.trans
    rw [mul_comm _ ((family q σ).card:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (half_le_self he.le) hH'.le) hp.le

theorem first_accurate (hf : BoundedVariationOn f (Set.Icc 0 1)) (hd : 0 < ρ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, accuracy f 0 X ρ ε := by
  filter_upwards [signed_at_top hf hd he,first_asymptotic hf hd (half_pos he),
    eventually_ge_atTop (2:ℝ)] with X ht ha hx
  exact ht ⟨le_rfl,hx,by nlinarith⟩ ha

end
end PrimeVariance.AtOne
