module

public import ProofNotes.LateTerms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single-modulus large sieve for the discarded terms -/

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

/-- Lemma 4.1 reduced to one modulus, with arbitrary real starting point. -/
theorem one_sieve (t : Endpoints.Window x Z) (q : ℕ) [NeZero q] (hu : (q:ℝ) ≤ Z)
    (σ : Sign) (z : ℕ → ℂ) :
    ∑ χ ∈ family q σ, ‖evalSum (interval x Z) z χ‖^2 ≤
      60*Z*∑ n ∈ interval x Z, ‖z n‖^2 := by
  let v : Unit → ℕ := fun _ => q
  have : ∀ i, NeZero (v i) := fun _ => ⟨NeZero.ne q⟩
  have hc : Farey.CommonBound v q := fun _ _ => ⟨q,NeZero.pos q,le_rfl,dvd_refl q,dvd_refl q⟩
  let s := interval x Z
  let U := s.image (Nat.cast : ℕ → ℤ)
  have hz := zero_lt_one.trans t.lt
  have ht : ∀ m ∈ U, (⌊x⌋₊:ℤ) ≤ m ∧ (m:ℝ) ≤ ((⌊x⌋₊:ℤ):ℝ)+2*Z := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    have hh := (Pairs.mem_interval t.start hz.le).mp hn
    simp only [Int.cast_natCast,Int.ofNat_le]
    exact ⟨(mem_Ioc.mp hn).1.le,by linarith [Nat.lt_floor_add_one x,t.lt]⟩
  have h := LargeSieve.sieve v (fun _ _ _ => Subsingleton.elim _ _) hc
    (by positivity) (show 1 ≤ 2*Z by linarith [t.lt]) U ⌊x⌋₊ ht (fun m => z m.toNat)
  have hi : Set.InjOn (Nat.cast : ℕ → ℤ) s := Nat.cast_injective.injOn
  simp only [U,sum_image hi,Fintype.sum_sigma,Fintype.sum_unique,LargeSieve.kernel,
    Int.cast_natCast,Int.toNat_natCast] at h
  change (∑ χ : ↥(primitive q), ‖∑ n ∈ s, z n * (χ.val : DC q) n‖^2) ≤ _ at h
  rw [sum_coe_sort (primitive q) (fun χ => ‖∑ n ∈ s, z n * χ n‖^2)] at h
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans
    (h.trans (mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)))

theorem enough_characters :
    ∀ᶠ Z : ℝ in atTop, ∀ {q : ℕ} [NeZero q],
      Z ≤ 2*q*Real.log Z → (q:ℝ) ≤ Z → q%4 ≠ 2 → ∀ σ, 0 < (family q σ).card →
        Z ≤ 16*(Real.log Z)^3*(family q σ).card := by
  filter_upwards [totient_saving zero_lt_one zero_lt_one,eventually_gt_atTop (1:ℝ)]
    with Z ht hz q hq hl hu h4 σ hm
  have hh := ht hu
  rw [Real.rpow_one,one_mul] at hh
  have hL := Real.log_pos hz
  have h := (parity_size h4 hm).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) (by norm_num))
      (by positivity))
  linarith only [hl,mul_le_mul_of_nonneg_right h hL.le]

theorem discard_mean :
    ∀ᶠ Z : ℝ in atTop, ∀ {x B : ℝ} {g h : ℕ → ℝ} {z : ℕ → ℂ},
      Endpoints.Window x Z → PrimeWeights x Z g → PrimeWeights x Z h →
      (∀ n ∈ interval x Z, ‖z n‖ ≤ B) →
      ∀ {q : ℕ} [NeZero q], Z ≤ 2*q*Real.log Z → (q:ℝ) ≤ Z → q%4 ≠ 2 →
      ∀ σ, 0 < (family q σ).card →
        mean q σ (fun χ =>
          ‖evalSum (interval x Z) (remainderTerm x Z (modulate (g-h) z)) χ‖^2) ≤
          B^2*(Z/Real.log Z) := by
  filter_upwards [enough_characters,remainder_sum,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (140:ℝ))]
    with Z hM hs hL x B g h z t hw hv hz q hq hl hu h4 σ hm
  have hl' := Real.log_pos t.lt
  have hp := zero_lt_one.trans t.lt
  have hm' : (0:ℝ) < (family q σ).card := Nat.cast_pos.mpr hm
  rw [mean,div_le_iff₀ hm']
  apply (one_sieve t q hu σ _).trans
  apply (mul_le_mul_of_nonneg_left (hs t hw hv hz) (by positivity)).trans
  have hi : 60*19*Z ≤ (Real.log Z)^5*(family q σ).card := by
    have hh : (60:ℝ)*19*16 ≤ (Real.log Z)^2 := by nlinarith
    linarith only [hM hl hu h4 σ hm,mul_le_mul_of_nonneg_right hh
      (by positivity : 0 ≤ (Real.log Z)^3*(family q σ).card)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hi (sq_nonneg B)]

end
end PrimeVariance.ConductorSieve
