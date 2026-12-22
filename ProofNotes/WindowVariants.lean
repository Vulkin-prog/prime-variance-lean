module

public import ProofNotes.SparseConductors
public import ProofNotes.LocalVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Return to the complex variance in the paper and the actual counts of primes -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.Endpoints
@[expose] public section

open Pairs Unweighted Mixed BandOverlap

variable {x X Y Z C A D ε δ : ℝ} {S T : Finset ℕ} {d h n m p q : ℕ}
variable {g : ℕ → ℕ} {w : ℕ → ℝ} {c : ℕ → ℂ}

variable {f : ℝ → ℂ} {ρ γ β : ℝ}

def on_primes (w : ℕ → ℝ) (n : ℕ) := if n.Prime then w n else 0

theorem Window.mangoldt (t : Window x Z) : PrimeWeights x Z vonMangoldt := by
  refine ⟨⟨t.subset,fun n hn => ?_⟩,fun p _ hp => (vonMangoldt_apply_prime hp).ge⟩
  have hi := within_initial _ _ (t.subset hn)
  exact ⟨vonMangoldt_nonneg,vonMangoldt_le_log.trans
    (Real.log_le_log (by exact_mod_cast hi.1) hi.2),fun _ => le_rfl⟩

theorem Window.supported (t : Window x Z)
    (hw : ∀ p ∈ localPrimes x Z, Real.log p ≤ w p ∧ w p ≤ Real.log (x+Z)) :
    PrimeWeights x Z (on_primes w) := by
  refine ⟨⟨t.subset,fun n hn => ?_⟩,fun p hp hu => ?_⟩
  · by_cases hp : n.Prime
    · obtain ⟨hl,hu⟩ := hw n (mem_filter.mpr ⟨hn,hp⟩)
      rw [on_primes,ite_eq_left hp]
      exact ⟨(Real.log_nonneg (by exact_mod_cast hp.one_le)).trans hl,hu,fun h => (h hp).elim⟩
    · rw [on_primes,ite_eq_right hp]
      exact ⟨le_rfl,(Real.log_pos t.end_lt).le,fun _ => vonMangoldt_nonneg⟩
  · rw [on_primes,ite_eq_left hu]
    exact (hw p (mem_filter.mpr ⟨hp,hu⟩)).1

theorem Window.prime_log (t : Window x Z) {p : ℕ} (hp : p ∈ localPrimes x Z) :
    Real.log p ≤ Real.log (x+Z) := by
  have hi := within_initial _ _ (t.subset (mem_filter.mp hp).1)
  exact Real.log_le_log (by exact_mod_cast hi.1) hi.2

theorem Window.theta (t : Window x Z) : PrimeWeights x Z (on_primes logWeight) :=
  t.supported fun _ hp => ⟨le_rfl,t.prime_log hp⟩

theorem Window.counts (t : Window x Z) :
    PrimeWeights x Z (on_primes (fun _ => Real.log (x+Z))) :=
  t.supported fun _ hp => ⟨t.prime_log hp,le_rfl⟩

def paper (f : ℝ → ℂ) (x Z ε : ℝ) (q : ℕ) [NeZero q] (P : Prop) :=
  let H := Z*Real.log (x+Z)
  |Dvariance q f x Z - H*energyOn 1 f| ≤ ε*H ∧
  (P → q%4 ≠ 2 → ∀ σ, |mean q σ (fun χ => ‖Mixed.D f x Z χ‖^2) - H*energyOn 1 f| ≤ ε*H)

theorem paper_agrees (t : Window x Z) (h : agreement f x Z ρ ε) (q : ℕ) [NeZero q]
    (hl : Z/(Real.log Z)^(1-ρ) ≤ (q:ℝ)) (hu : (q:ℝ) ≤ Z) :
    paper f x Z ε q (Z*multiplicity q ≤ q*(Real.log Z)^(1-ρ)) := by
  have hp := Real.log_pos t.lt
  obtain ⟨hs,ht⟩ := h t.mangoldt q hu
  simp only [paper,Dvariance_eq]
  exact ⟨hs ((div_le_iff₀ (by positivity)).mp hl),ht⟩

theorem paper_off (t : Window x Z) (h : outside f x Z γ β ε) (q : ℕ) [NeZero q]
    (hl : Z/(Real.log Z)^γ ≤ (q:ℝ)) (hu : (q:ℝ) ≤ Z) :
    paper f x Z ε q (q ∉ exceptional Z β) := by
  simp only [paper,Dvariance_eq]
  exact h t.mangoldt q hl hu

def statistics (x Z ε : ℝ) (q : ℕ) [NeZero q] (P : Prop) :=
  let L := Real.log (x+Z)
  |variance q (interval x Z) Λ - Z*L| ≤ ε*(Z*L) ∧
  |variance q (localPrimes x Z) logWeight - Z*L| ≤ ε*(Z*L) ∧
  |localCountVariance q x Z - Z/L| ≤ ε*(Z/L) ∧
  (P → q%4 ≠ 2 → ∀ σ,
    |mean q σ (fun χ => ‖twist (interval x Z) Λ χ‖^2) - Z*L| ≤ ε*(Z*L) ∧
    |mean q σ (fun χ => ‖twist (localPrimes x Z) logWeight χ‖^2) - Z*L| ≤ ε*(Z*L) ∧
    |mean q σ (fun χ => ‖∑ p ∈ localPrimes x Z, χ p‖^2) - Z/L| ≤ ε*(Z/L))

theorem unit_twist (x Z : ℝ) (w : ℕ → ℝ) (χ : DC q) :
    evalSum (interval x Z) (modulate w (sample (fun _ => 1) x Z)) χ =
      twist (interval x Z) w χ := by
  simp only [evalSum,modulate,sample,mul_one,twist]

theorem supported_twist (x Z : ℝ) (w : ℕ → ℝ) (χ : DC q) :
    twist (interval x Z) (on_primes w) χ = twist (localPrimes x Z) w χ := by
  simp only [twist,localPrimes,sum_filter,on_primes,apply_ite Complex.ofReal,Complex.ofReal_zero,
    ite_mul,zero_mul]

theorem log_scale (L : ℝ) (F : Finset (DC q)) (A : ℝ) (x Z : ℝ) :
    (∑ χ ∈ F, ‖twist (localPrimes x Z) (fun _ => L) χ‖^2)/A =
      (∑ χ ∈ F, ‖twist (localPrimes x Z) ones χ‖^2)/A*L^2 := by
  have he (χ : DC q) :
      twist (localPrimes x Z) (fun _ => L) χ = (L:ℂ)*twist (localPrimes x Z) ones χ := by
    simp only [twist,ones,Complex.ofReal_one,one_mul,mul_sum]
  simp only [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← mul_sum]
  ring

theorem undo (L : ℝ) (hl : 0 < L)
    (h : |A*L^2-Z*L| ≤ ε*(Z*L)) : |A-Z/L| ≤ ε*(Z/L) := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hl)
  rw [← abs_of_nonneg (sq_nonneg L),← abs_mul,abs_of_nonneg (sq_nonneg L)]
  convert h using 1
  · congr 1
    field_simp
  · field_simp

theorem statistics_of_variance (t : Window x Z) {P : Prop} [NeZero q]
    (h : ∀ {w : ℕ → ℝ}, PrimeWeights x Z w →
      let F := evalSum (interval x Z) (modulate w (sample (fun _ => 1) x Z)) (q := q)
      let H := Z*Real.log (x+Z)
      |liftedMass q F - H*energyOn 1 (fun _ => 1)| ≤ ε*H ∧
      (P → q%4 ≠ 2 → ∀ σ,
        |mean q σ (fun χ => ‖F χ‖^2) - H*energyOn 1 (fun _ => 1)| ≤ ε*H)) :
    statistics x Z ε q P := by
  have hψ := h t.mangoldt
  have hθ := h t.theta
  have hπ := h t.counts
  have hl := Real.log_pos t.end_lt
  simp only [one_energy,mul_one,liftedMass,mean,unit_twist,supported_twist] at hψ hθ hπ
  simp only [log_scale] at hπ
  simp only [statistics,← variance_eq_localCount,parseval,mean]
  refine ⟨hψ.1,hθ.1,undo _ hl hπ.1,?_⟩
  intro hp h4 σ
  refine ⟨hψ.2 hp h4 σ,hθ.2 hp h4 σ,?_⟩
  simpa only [twist,ones,Complex.ofReal_one,one_mul] using undo _ hl (hπ.2 hp h4 σ)

theorem statistics_agree (t : Window x Z) (h : agreement (fun _ => 1) x Z ρ ε)
    (q : ℕ) [NeZero q] (hl : Z/(Real.log Z)^(1-ρ) ≤ (q:ℝ)) (hu : (q:ℝ) ≤ Z) :
    statistics x Z ε q (Z*multiplicity q ≤ q*(Real.log Z)^(1-ρ)) := by
  have hp := Real.log_pos t.lt
  apply statistics_of_variance t
  intro w hw
  obtain ⟨hs,ht⟩ := h hw q hu
  exact ⟨hs ((div_le_iff₀ (by positivity)).mp hl),ht⟩

theorem statistics_off (t : Window x Z) (h : outside (fun _ => 1) x Z γ β ε)
    (q : ℕ) [NeZero q] (hl : Z/(Real.log Z)^γ ≤ (q:ℝ)) (hu : (q:ℝ) ≤ Z) :
    statistics x Z ε q (q ∉ exceptional Z β) :=
  statistics_of_variance t (fun {_} hw => h hw q hl hu)

end
end PrimeVariance.Endpoints
