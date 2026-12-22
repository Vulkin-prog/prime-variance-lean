module

public import ProofNotes.ConductorLevel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sieve applied to general complex coefficients on a translated interval -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.ConductorSieve
@[expose] public section

open Pairs BandOverlap
variable {q d e p n m i j : ℕ} {u s t v w : Finset ℕ}
variable {X Y Z R T C D H L B E M N a b c r ρ κ δ ε η : ℝ} {σ : Sign}

open DirichletCharacter

open Endpoints
variable {x : ℝ} {a₁ a₂ z : ℕ → ℂ} {g h : ℕ → ℝ} {S : Finset ℕ}

theorem preserved (hd : d ∣ q) (S : Finset ℕ) (z : ℕ → ℂ) (χ : DC d) :
    evalSum S z (changeLevel hd χ) = evalSum (units q S) z χ := by
  rw [evalSum_units,evalSum]
  refine sum_congr rfl fun n hn => ?_
  rw [changeLevel_eq_cast_of_dvd χ hd,residue_eq hn,ZMod.cast_natCast hd]

theorem same_units (hd : d ∣ q) (S : Finset ℕ) :
    units d (units q S) = units q S :=
  filter_true_of_mem (fun _ hn => ((mem_filter.mp hn).2).coprime_dvd_right hd)

theorem measured [NeZero q] (hs : s ⊆ q.primeFactors) (S : Finset ℕ) (z : ℕ → ℂ) :
    observed univ missing (fun χ : DC q => ‖evalSum S z χ‖^2) s =
      ∑ χ : DC (q/modulus s), ‖evalSum (units q S) z χ‖^2 := by
  rw [observed_eq hs]
  simp only [preserved]

/-- Every conductor level has the same diagonal since the original
character is evaluated on integers coprime to q. -/
theorem control_levels :
    ∀ᶠ Z : ℝ in atTop, ∀ {x B : ℝ} {g : ℕ → ℝ} {z : ℕ → ℂ},
      Window x Z → allowed (x+Z) (interval x Z) g → (∀ n ∈ interval x Z, ‖z n‖ ≤ B*g n) →
      ∀ q : ℕ, ∀ [NeZero q],
        controlled univ missing (fun χ : DC q => ‖evalSum (interval x Z) z χ‖^2)
          q.primeFactors (cost q) (q.totient * Endpoints.diagonal q (interval x Z) z)
          (B^2*Cdiff*Z^2) := by
  filter_upwards [differences] with Z hp x B g z t hw hz q hq s hs
  have hd := Nat.div_dvd_of_dvd (divides hs)
  let d := q/modulus s
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos _)).ne'⟩
  let S := interval x Z
  have hu := units_sub q S
  have h₀ := sum_all (q := d) (c := z) (S := units q S) (A := B) (w := g)
    (fun n hn => hz n (hu hn))
  have he : units d (units q S) = units q S := same_units hd S
  have he' : Endpoints.diagonal d (units q S) z = Endpoints.diagonal q S z := by
    rw [Endpoints.diagonal,he,Endpoints.diagonal]
  rw [he',he] at h₀
  rw [measured hs,mul_right_comm (q.totient:ℝ),← quotient_mass hs]
  refine h₀.trans ?_
  have hi := hp t hw hu d
  have ht := totient_pos d
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi ht.le)
    (sq_nonneg B)).trans_eq (by field_simp)

/-- No factor 2^ω(q) is needed in this one-sided comparison. The
squared denominator cancels both powers of q/φ(q) in the error. -/
theorem cancel_mass [NeZero q] (hm : 0 < (family q σ).card)
    (hC : 0 < C) (hD : 0 ≤ D) (hE : 0 ≤ E) (hM : 0 < M) (hT : total q ≤ C*M)
    (h : H*M^2 ≤ q.totient*D*M + E) :
    H/(family q σ).card ≤ 5*C*D + 5*C^2*E/q := by
  let m := ((family q σ).card:ℝ)
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have ht := totient_pos q
  have hv : 0 < m := Nat.cast_pos.mpr hm
  have h₀ : 15*(q.totient:ℝ)^2 ≤ 64*(q:ℝ)*m := by
    unfold m
    exact_mod_cast Fractional.totient_constant q σ hm
  have h₁ : (q.totient:ℝ)^2 ≤ 5*(q:ℝ)*m := by
    linarith [show 0 ≤ (q:ℝ)*m by positivity]
  rw [total,div_le_iff₀ ht] at hT
  have h₂ : (q.totient:ℝ) ≤ 5*C*m*M := by
    apply le_of_mul_le_mul_right _ ht
    exact (show (q.totient:ℝ)*q.totient ≤ 5*(q:ℝ)*m by linarith).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (by norm_num : (0:ℝ) ≤ 5))
        hv.le).trans_eq (by ring))
  have h₃ : (q:ℝ) ≤ 5*C^2*m*M^2 :=
    hT.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (by ring))
  change H/m ≤ _
  rw [div_le_iff₀ hv,add_mul]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hM)
  apply h.trans
  rw [add_mul]
  refine add_le_add ?_ ?_
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hD)
      hM.le).trans_eq (by ring)
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right h₃ hE]

theorem energy_bound (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z : ℝ in atTop, ∀ {x B : ℝ} {g : ℕ → ℝ} {z : ℕ → ℂ},
      Window x Z → allowed (x+Z) (interval x Z) g → (∀ n ∈ interval x Z, ‖z n‖ ≤ B*g n) →
      ∀ q : ℕ, ∀ [NeZero q], (q:ℝ) ≤ Z → ∀ σ, 0 < (family q σ).card →
        mean q σ (fun χ => ‖evalSum (interval x Z) z χ‖^2) ≤
          5*C*Endpoints.diagonal q (interval x Z) z +
            5*C^2*((Real.log Z)^ε*(B^2*Cdiff*Z^2))/q := by
  let κ := ε/48
  have hk : 0 < κ := by unfold κ; positivity
  let C := 2*Real.exp (4/κ)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [control_levels,truncated hk,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1:ℝ))] with Z hc ht hl x B g z t hw hz q hq hu σ hm
  let R := ((Real.log Z)^κ)^8
  have hR : 1 ≤ R := one_le_pow₀ (Real.one_le_rpow hl hk.le)
  have h₀ := zero_lt_one.trans_le hR
  have hD : 0 ≤ Endpoints.diagonal q (interval x Z) z := sum_nonneg fun _ _ => sq_nonneg _
  have hx := Cdiff_nonneg
  have h := sift (T := family q σ) (subset_univ _)
    (fun χ hχ => primitive_missing χ (mem_filter.mp hχ).1)
    (fun _ _ => sq_nonneg _) (primes_of q) (cost_bounds q) (by positivity) (by positivity)
    (hc t hw hz q) h₀.le
  have hh : R^6 = (Real.log Z)^ε := by
    unfold R κ
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hl),
      ← Real.rpow_mul_natCast (zero_le_one.trans hl)]
    congr 1
    push_cast
    ring
  rw [hh] at h
  exact cancel_mass hm hC hD (by positivity)
    (zero_lt_one.trans_le (mass_one 0 (primes_of q) hR)) (ht hu) h

end
end PrimeVariance.ConductorSieve
