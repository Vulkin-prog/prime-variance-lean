module

public import PrimeVariance.RatioPower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The even moments of the truncated polynomial -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}
variable {σ τ : Equiv.Perm (Fin k)}
variable {ι : Type*} {δ : ℝ} {a₁ a₂ b₁ b₂ z t : ℂ}
variable {m : ℕ} [NeZero m] {V : Box k} {i₀ j₀ : Fin k}
variable {S : Finset Nat.Primes} {α ε : ℝ}
variable {d j e f l r₀ : ℕ} {P J : ℝ} {p₀ : Nat.Primes} {Z : ℕ → ℂ}
variable {s T : Finset ℕ} {a₀ : ℕ} {χ : DC q} {sign : Sign}

def triples (Y P J : ℝ) (q : ℕ) :=
  (nodes (band Y P) q).sigma fun i => Cost.freqs q J i.2

theorem triple_mem (hJ : 0 ≤ J) (t : ↥(triples Y P J q)) :
    t.val.1 ∈ nodes (band Y P) q ∧ (t.val.2:ℝ) ≤ J ∧
      0 < t.val.2 ∧ t.val.2.Coprime (t.val.1.2*q) := by
  obtain ⟨hl,hr⟩ := mem_sigma.mp t.property
  exact ⟨hl,(Cost.mem_freqs hJ _ _).mp hr⟩

def table (Y : ℝ) (q : ℕ) (hP : 0 ≤ P) (hJ : 0 ≤ J) :
    RatioTable ↥(triples Y P J q) q P J where
  num i := i.val.1.2
  den i := i.val.2
  num_pos i := (node_pos (triple_mem hJ i).1).2
  den_pos i := (triple_mem hJ i).2.2.1
  num_le i := node_upper hP (triple_mem hJ i).1
  den_le i := (triple_mem hJ i).2.1
  num_unit i := (node_mem (triple_mem hJ i).1).2.1
  den_unit i := (Nat.coprime_mul_iff_right.mp (triple_mem hJ i).2.2.2).2

def coefficient (H Y : ℝ) (w W : 𝓢(ℝ, ℂ)) (i : Σ _ : (Σ _ : ℕ, ℕ), ℕ) :=
  (√Y:ℂ) * (coeff H Y w i.1.1 i.1.2 * W (i.2 * Y / i.1.2))

theorem eval_table (H Y : ℝ) (q : ℕ) (w W : 𝓢(ℝ, ℂ)) (Z : ℕ → ℂ) (hP : 0 ≤ P) (hJ : 0 ≤ J) :
    (table Y q hP hJ).eval (fun t => coefficient H Y w W t.val) Z =
      shortPoly (band Y P) q H Y J w W Z := by
  change (∑ t : ↥(triples Y P J q), coefficient H Y w W t.val *
    ratio Z t.val.1.2 t.val.2) = _
  rw [sum_coe_sort (triples Y P J q) (fun t => coefficient H Y w W t *
    ratio Z t.1.2 t.2),triples,sum_sigma]
  simp only [coefficient,Cost.freqs,sum_filter,shortPoly,partialPoly,packet,mul_sum,
    waveMode,mul_ite,mul_zero,mul_assoc]

theorem table_support (hs : cover S n) (hp : P ≤ n) (hj : J ≤ n)
    (Y : ℝ) (q : ℕ) (hP : 0 ≤ P) (hJ : 0 ≤ J) :
    (table Y q hP hJ).Supported S 1 n := by
  let R := table Y q hP hJ
  have hh : rad (coprimePart q S) ∣ rad S := rad_mono (filter_subset _ _)
  constructor
  · intro i
    rw [pow_one]
    have hd : Squarefree (R.num i) :=
      (Nat.squarefree_mul_iff.mp (band_sqfree
        (node_mem (triple_mem hJ i).1).2.2)).2.2
    exact (hs.dvd_sqfree hd (by exact_mod_cast (R.num_le i).trans hp) (R.num_unit i)).trans hh
  · intro i
    have hu : R.den i ≤ n := by exact_mod_cast (R.den_le i).trans hj
    exact (hs.dvd_pow (R.den_pos i) hu (R.den_unit i)).trans (pow_dvd_pow_of_dvd hh _)

def FractionEstimate (q : ℕ) (σ : Sign) (ε : ℝ) :=
  0 < (family q σ).card ∧
  ∀ {ι : Type} [Fintype ι] {U J : ℝ}, 0 < U → 0 < J →
    ∀ (B : FractionBox ι q U J) (c : ι → ℂ),
      |mean q σ (fun χ => ‖B.polynomial c χ‖ ^ 2) - ∑ i, ‖c i‖ ^ 2| ≤
        U * J * (q : ℝ) ^ (-1 + ε) * ∑ i, ‖c i‖ ^ 2

theorem estimates_eventually (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, q % 4 ≠ 2 → ∀ σ : Sign, FractionEstimate q σ ε :=
  lemma_6_1 hε

theorem table_moment {ι : Type} [Fintype ι] {R : RatioTable ι q P J}
    (hs : R.Supported S 1 n) (hm : k+n*k < m) (hP : 0 < P) (hJ : 0 < J)
    (he : FractionEstimate q sign ε) (c : ι → ℂ) :
    |mean q sign (fun χ => ‖R.eval c (liftChar χ)‖^(2*k)) -
      averageMoment k (fun x : Sample S m => R.eval c (phaseN x))| ≤
      (P*J)^k * (q:ℝ)^(-1+ε) * averageMoment k (fun x : Sample S m => R.eval c (phaseN x)) := by
  simp_rw [R.character_identity c _ k,hs.power_diagonal hm c,mul_pow]
  exact he.2 (by positivity) (by positivity) _ _

theorem short_moment (hs : cover S n) (hp : P ≤ n) (hj : J ≤ n) (hm : k+n*k < m)
    (hP : 0 < P) (hJ : 0 < J) (he : FractionEstimate q sign ε)
    (H Y : ℝ) (w W : 𝓢(ℝ, ℂ)) :
    |mean q sign (fun χ => ‖shortPoly (band Y P) q H Y J w W (liftChar χ)‖^(2*k)) -
      averageMoment k (fun x : Sample S m => shortPoly (band Y P) q H Y J w W (phaseN x))| ≤
      (P*J)^k * (q:ℝ)^(-1+ε) *
        averageMoment k (fun x : Sample S m => shortPoly (band Y P) q H Y J w W (phaseN x)) := by
  have ht := table_moment (table_support hs hp hj Y q hP.le hJ.le) hm hP hJ he
    (fun t => coefficient H Y w W t.val)
  simpa only [eval_table] using ht


end Gaussian

end
end PrimeVariance
