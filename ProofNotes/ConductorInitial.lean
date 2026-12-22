module

public import ProofNotes.ConductorLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Control of the three prime sums on the initial interval -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open Endpoints AtOne
variable {z : ℕ → ℂ} {g h : ℕ → ℝ} {F : Finset (DC q)} {t₀ : ℝ} {f : ℝ → ℂ}

theorem reference_upper (hx : 1 < X) (hz : ∀ n ∈ interval 0 X, ‖z n‖ ≤ B) :
    reference 0 X z ≤ (Real.log 4 + 4) * B^2 * (X*Real.log X) := by
  have hp := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  rw [reference,zero_add]
  have hi : ∑ n ∈ interval 0 X, Λ n * ‖z n‖^2 ≤
      ((Real.log 4 + 4)*X)*B^2 := by
    refine le_trans (sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hz n hn) 2) vonMangoldt_nonneg)) ?_
    rw [← sum_mul,interval_zero,Unweighted.initial_psi]
    exact mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self hp.le) (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left hi hl.le).trans_eq (by ring)

/-- Upper bound for arbitrary complex coefficients and prime weights,
plus the mean square of the change in prime weights. -/
theorem initial_sums (hr : 0 < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ X : ℝ in atTop, ∀ {B : ℝ} {g h : ℕ → ℝ} {z : ℕ → ℂ},
        PrimeWeights 0 X g → PrimeWeights 0 X h → (∀ n ∈ interval 0 X, ‖z n‖ ≤ B) →
        ∀ {q : ℕ} [NeZero q], X ≤ q*(Real.log X)^(1-ρ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ,
          0 < (family q σ).card ∧
          primeMean q σ (interval 0 X) g z ≤ C*B^2*normalizer X^2 ∧
          gapMean q σ (interval 0 X) g h z ≤ ε*B^2*normalizer X^2 := by
  obtain ⟨C,hC,hc⟩ := uniform_control hr
  have hp := Real.log_pos (by norm_num : (1:ℝ)<4)
  refine ⟨C*(Real.log 4+4)+1,le_add_of_nonneg_left (by positivity),?_⟩
  intro ε he
  filter_upwards [hc (lt_min zero_lt_one he),eventually_ge_atTop (2:ℝ)] with X ht hx B g h z
    hg hh hz q hq hl hu h4 σ
  have t : Window 0 X := ⟨le_rfl,hx,by nlinarith⟩
  have h₀ := zero_lt_one.trans t.lt
  have h₁ := Real.log_pos t.lt
  obtain ⟨hm,hv,hr'⟩ := ht t hg hh hz hl hu h4 σ
  rw [normalizer_sq t.lt]
  refine ⟨hm,hv.trans ?_,hr'.trans (by gcongr; exact min_le_right _ _)⟩
  have hi := mul_le_mul_of_nonneg_left (reference_upper t.lt hz) hC.le
  linarith only [hi,mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) ε)
    (by positivity : 0 ≤ B^2*(X*Real.log X))]

def bounded (X C ε : ℝ) (q : ℕ) (F : Finset (DC q)) (M : ℝ) :=
  0 < M ∧ (F.card:ℝ) ≤ M ∧
  (∑ χ ∈ F, ‖AtOne.psi X q χ‖^2) ≤ C*M*normalizer X^2 ∧
  (∑ χ ∈ F, discrepancy X q χ^2) ≤ ε^2*M*normalizer X^2

theorem primitive_control (hr : 0 < ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      X ≤ q*(Real.log X)^(1-ρ) → (q:ℝ) ≤ X → q%4 ≠ 2 → ∀ σ,
        bounded X C ε q (family q σ) (family q σ).card := by
  obtain ⟨C,hC,h⟩ := initial_sums hr
  refine ⟨C,hC,?_⟩
  intro ε he
  filter_upwards [h (by positivity : 0 < ε^2/4),eventually_ge_atTop (2:ℝ)]
    with X ht hx q hq hl hu h4 σ
  have t : Window 0 X := ⟨le_rfl,hx,by nlinarith⟩
  let z := Mixed.sample (fun _ => 1) 0 X
  have hz : ∀ n ∈ interval 0 X, ‖z n‖ ≤ 1 := fun n _ => by simp [z,Mixed.sample]
  obtain ⟨hm,hv,hθ⟩ := ht t.mangoldt t.theta hz hl hu h4 σ
  have hπ := (ht t.mangoldt t.counts hz hl hu h4 σ).2.2
  have hp : (0:ℝ) < (family q σ).card := Nat.cast_pos.mpr hm
  have h₁ := experiment_psi X q
  have h₂ := experiment_theta X q
  have h₃ := experiment_counts X q
  unfold experiment at h₁ h₂ h₃
  simp only [primeMean,gapMean,mean,z,h₁,h₂,h₃,one_pow,mul_one,div_le_iff₀ hp] at hv hθ hπ
  refine ⟨hp,le_rfl,by linarith only [hv],?_⟩
  have hi (χ : DC q) :
      discrepancy X q χ^2 ≤ 2*‖AtOne.psi X q χ-AtOne.theta X q χ‖^2 + 2*‖AtOne.psi X q χ-AtOne.count X q χ‖^2 := by
    unfold discrepancy
    nlinarith [sq_nonneg (‖AtOne.psi X q χ-AtOne.theta X q χ‖-‖AtOne.psi X q χ-AtOne.count X q χ‖)]
  apply (sum_le_sum (fun χ _ => hi χ)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  linarith only [hθ,hπ]

end
end PrimeVariance.ConductorSieve
