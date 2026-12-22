module

public import ProofNotes.ExactSurvival
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Projecting to one sign before applying the conductor sieve -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open Endpoints Mixed Unweighted
variable {x : ℝ} {a₁ a₂ z : ℕ → ℂ} {g h : ℕ → ℝ} {S : Finset ℕ}

open AtOne DirichletCharacter
variable {k : ℕ}

theorem projected_card (d : ℕ) [NeZero d] (σ : Sign) :
    |((allSigns d σ).card:ℝ) - halfMass d| ≤ 2 := by
  by_cases hd : 2 < d
  · rw [all_card d hd σ,sub_self,abs_zero]
    norm_num
  have he : ((allSigns d σ).card:ℝ) ≤ d.totient :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans_eq (level_count d)
  have ht : (d.totient:ℝ) ≤ 2 := by exact_mod_cast (Nat.totient_le d).trans (not_lt.mp hd)
  rw [halfMass,abs_le]
  constructor <;> linarith [(Nat.cast_nonneg (α := ℝ) (allSigns d σ).card)]

theorem diagonal_trivial (q : ℕ) (hz : ∀ n ∈ S, ‖z n‖ ≤ B*g n) :
    Endpoints.diagonal q S z ≤ B^2*(∑ n ∈ S, g n)^2 := by
  have hh : ∑ n ∈ S, ‖z n‖ ≤ B*(∑ n ∈ S, g n) := by rw [mul_sum]; exact sum_le_sum hz
  calc
    _ ≤ ∑ n ∈ S, ‖z n‖^2 :=
      sum_le_sum_of_subset_of_nonneg (units_sub _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ (∑ n ∈ S, ‖z n‖)^2 := sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)
    _ ≤ _ := (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) hh 2).trans_eq (mul_pow ..)

theorem measured_sign [NeZero q] (hs : s ⊆ q.primeFactors)
    (S : Finset ℕ) (z : ℕ → ℂ) (σ : Sign) :
    observed (allSigns q σ) missing (fun χ => ‖evalSum S z χ‖^2) s =
      ∑ χ ∈ allSigns (q/modulus s) σ, ‖evalSum (units q S) z χ‖^2 := by
  let G := fun χ : DC q => if χ (-1) = σ.val then ‖evalSum S z χ‖^2 else 0
  have he : observed (allSigns q σ) missing (fun χ => ‖evalSum S z χ‖^2) s =
      observed univ missing G s := by
    rw [observed,allSigns,sum_filter,observed]
    exact sum_congr rfl fun χ _ => by
      by_cases h : s ⊆ missing χ <;> simp [h,G]
  rw [he,observed_eq hs,allSigns,sum_filter]
  simp only [G,lift_sign,preserved]

/-- The extra diagonal error at levels d ≤ 2 is absorbed by the mass bound.
This lets the statement include all subsets of the prime divisors. -/
theorem signed_comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ {x B : ℝ} {w : ℕ → ℝ} {z : ℕ → ℂ},
      Endpoints.Window x Z → allowed (x+Z) (interval x Z) w → ∀ {S}, S ⊆ interval x Z →
      (∀ n ∈ S, ‖z n‖ ≤ B*w n) → ∀ d : ℕ, ∀ [NeZero d], (d:ℝ) ≤ Z → ∀ σ,
        |(∑ χ ∈ allSigns d σ, ‖evalSum S z χ‖^2) - halfMass d * Endpoints.diagonal d S z| ≤
          B^2*C*Z^2*(1+Real.log (Real.log Z)) := by
  obtain ⟨C,hC,h⟩ := one_level
  have hc := Cdiff_nonneg
  refine ⟨C+2*(Cdiff+72),by positivity,?_⟩
  filter_upwards [h,square_weight,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ))] with Z ht hp hl x B w z t hw S hs hz d hd hu σ
  have hn := Real.log_nonneg hl
  have hu' := (units_sub d S).trans hs
  have he := offdiag (allSigns d σ) hz
  have hf := sum_le_sum (s := units d S) fun n hen =>
    sum_le_sum (s := (units d S).erase n) fun m hem =>
      single_coeff hen (mem_erase.mp hem).2
        (hw.2 n (hu' hen)).1 (hw.2 m (hu' (mem_erase.mp hem).2)).1 σ
  have hh := he.trans (mul_le_mul_of_nonneg_left (hf.trans (ht t hw hu' d hu)) (sq_nonneg B))
  have hi := (diagonal_trivial d hz).trans (mul_le_mul_of_nonneg_left (hp t hw hs) (sq_nonneg B))
  have h₀ : 0 ≤ Endpoints.diagonal d S z := sum_nonneg fun _ _ => sq_nonneg _
  apply (abs_sub_le _ (((allSigns d σ).card:ℝ) * Endpoints.diagonal d S z) _).trans
  rw [← sub_mul,abs_mul,abs_of_nonneg h₀]
  apply (add_le_add hh (mul_le_mul (projected_card d σ) hi h₀ (by norm_num))).trans
  linarith only [show 0 ≤ B^2*(Cdiff+72)*Z^2*Real.log (Real.log Z) by positivity]

theorem signed_levels :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ {x B : ℝ} {g : ℕ → ℝ} {z : ℕ → ℂ},
      Endpoints.Window x Z → allowed (x+Z) (interval x Z) g → (∀ n ∈ interval x Z, ‖z n‖ ≤ B*g n) →
      ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ Z → ∀ σ,
        controlled (allSigns q σ) missing (fun χ => ‖evalSum (interval x Z) z χ‖^2)
          q.primeFactors (cost q) (halfMass q * Endpoints.diagonal q (interval x Z) z)
          (B^2*C*Z^2*(1+Real.log (Real.log Z))) := by
  obtain ⟨C,hC,h⟩ := signed_comparison
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with Z hp x B g z t hw hz q hq hq' σ s hs
  have hd := Nat.div_dvd_of_dvd (divides hs)
  let d := q/modulus s
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos _)).ne'⟩
  let S := interval x Z
  have hu := units_sub q S
  have hu' := (Nat.cast_le.mpr (Nat.div_le_self q (modulus s))).trans hq'
  have h₀ := hp t hw hu (fun n hn => hz n (hu hn)) d hu' σ
  have he : units d (units q S) = units q S := same_units hd S
  have he' : Endpoints.diagonal d (units q S) z = Endpoints.diagonal q S z := by
    rw [Endpoints.diagonal,he,Endpoints.diagonal]
  have hi : halfMass d = halfMass q * productLaw (cost q) s := by
    unfold d halfMass
    rw [quotient_mass hs]
    ring
  rw [he',hi,mul_right_comm (halfMass q)] at h₀
  rw [measured_sign hs]
  exact h₀

end
end PrimeVariance.ConductorSieve
