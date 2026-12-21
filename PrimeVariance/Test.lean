module

public import PrimeVariance.ParityTransform
public import PrimeVariance.Band
public import PrimeVariance.FractionMoment
public import PrimeVariance.SieveNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact transformation of the Selberg test and a weighted Cauchy bound -/

open Finset ArithmeticFunction
open scoped FourierTransform SchwartzMap Moebius ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section

def sharp (d : ℕ) : ℂ := (moebius d : ℂ) / d.totient

theorem sharp_norm_le (d : ℕ) : ‖sharp d‖ ≤ 1 / (d.totient : ℝ) := by
  rw [sharp, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_moebius_le d) (by positivity)

theorem sharp_norm {d : ℕ} (h : Squarefree d) : ‖sharp d‖ = 1 / (d.totient : ℝ) := by
  rw [sharp, norm_div, Complex.norm_natCast, Complex.norm_intCast]
  rw [← Int.cast_abs, abs_moebius_eq_one_of_squarefree h, Int.cast_one]

theorem sharp_split {a d : ℕ} (ha : Squarefree a) (hc : a.Coprime d) :
    sharp (a * d) * moebius a = 1 / (a.totient : ℂ) * sharp d := by
  rw [sharp, sharp, isMultiplicative_moebius.map_mul_of_coprime hc,
    Nat.totient_mul hc, Nat.cast_mul, Int.cast_mul]
  have h : (moebius a : ℂ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree ha
  calc
    _ = (moebius a : ℂ) ^ 2 * (1 / (a.totient : ℂ) * (moebius d / (d.totient : ℂ))) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by rw [h, one_mul]

/-- Ramanujan expansion on the integers, including any zero coefficients in the support. -/
def testWeight (s : Finset ℕ) (b : ℕ → ℂ) (n : ℤ) := ∑ d ∈ s, b d * ramanujan d n

variable {q : ℕ}

/-- The weighted sum Bχ of §2 on the whole line. For a test supported in (0,2)
only the positive integers below 2X occur. -/
def test (s : Finset ℕ) (b : ℕ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (X : ℝ) (χ : DC q) : ℂ :=
  ∑' n : ℤ, Φ (n / X) * testWeight s b n * χ n

theorem test_eq (s : Finset ℕ) (b : ℕ → ℂ) (Φ : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X)
    (χ : DC q) : test s b Φ X χ = ∑ d ∈ s, b d * Smooth.ramTwist Φ X d χ := by
  let f (d : ℕ) (n : ℤ) := (b d * ramanujan d n) * (χ n * Φ (n / X))
  have hs (d : ℕ) (_ : d ∈ s) : Summable (f d) := by
    by_cases hd : d = 0
    · simp [hd, f, ramanujan]
    refine Summable.of_norm_bounded
      ((Smooth.summable_character Φ hX.ne' χ).norm.mul_left (‖b d‖ * d.totient)) fun n => ?_
    unfold f
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ramanujan_norm_le (Nat.pos_of_ne_zero hd) n) (norm_nonneg _))
      (norm_nonneg _)
  calc
    _ = ∑' n, ∑ d ∈ s, f d n := by
      refine tsum_congr fun n => ?_
      simp only [testWeight, f, ← sum_mul]
      ring
    _ = _ := by
      rw [Summable.tsum_finsetSum hs]
      refine sum_congr rfl fun d _ => ?_
      rw [Smooth.ramTwist, ← tsum_mul_left]
      exact tsum_congr fun n => mul_assoc _ _ _

theorem test_slices [NeZero q] {s : Finset ℕ} (hs : ∀ l ∈ s, Squarefree l)
    (Φ : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) (χ : DC q) :
    test s sharp Φ X χ =
      ∑ a ∈ locals q, 1 / (a.totient : ℂ) * test (slice s q a) sharp Φ X χ := by
  rw [test_eq _ _ _ hX, sum_slices hs q]
  refine sum_congr rfl fun a ha => ?_
  rw [test_eq _ _ _ hX, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨haq,_,hsa⟩ := mem_locals.mp ha
  obtain ⟨_,had⟩ := (mem_slice (Nat.pos_of_ne_zero hsa.ne_zero)).mp hd
  obtain ⟨hc,_,hsd⟩ := Nat.squarefree_mul_iff.mp (hs (a*d) had)
  rw [Smooth.ramTwist_split Φ X χ hsa.ne_zero hsd.ne_zero hc haq,
    ← mul_assoc, sharp_split hsa hc, mul_assoc]

/-- The transformed polynomial over reduced fractions for denominators coprime to q. -/
def dual (s : Finset ℕ) (W : 𝓢(ℝ, ℂ)) (Y : ℝ) (χ : DC q) : ℂ :=
  ∑ d ∈ s, sharp d * ∑' j, Smooth.mode W Y χ d j

theorem test_dual [NeZero q] {s : Finset ℕ} (hs : ∀ d ∈ s, 0 < d ∧ d.Coprime q)
    (Φ : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) {χ : DC q} {σ : Sign}
    (hχ : χ ∈ family q σ) (hq : q ≠ 1) :
    test s sharp Φ X χ =
      ((X / q : ℝ) : ℂ) * gaussSum χ ZMod.stdAddChar * dual s (Smooth.G σ Φ) (X / q) χ := by
  rw [test_eq _ _ _ hX, dual, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  rw [Smooth.ramTwist_parity Φ hX hχ hq (hs d hd).1 (hs d hd).2, mul_left_comm]

theorem test_dual_norm [NeZero q] {s : Finset ℕ} (hs : ∀ d ∈ s, 0 < d ∧ d.Coprime q)
    (Φ : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) {χ : DC q} {σ : Sign}
    (hχ : χ ∈ family q σ) (hq : q ≠ 1) :
    ‖test s sharp Φ X χ‖ ^ 2 =
      X * ((X / q) * ‖dual s (Smooth.G σ Φ) (X / q) χ‖ ^ 2) := by
  have hp : χ.IsPrimitive := ((mem_family χ σ).mp hχ).1
  have := NeZero.pos q
  rw [test_dual hs Φ hX hχ hq, norm_mul, mul_pow, norm_mul, mul_pow, Smooth.norm_gauss hp,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp

theorem weighted_cauchy {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (f : ι → ℂ) :
    ‖∑ i ∈ s, (w i : ℂ) * f i‖ ^ 2 ≤
      (∑ i ∈ s, w i) * ∑ i ∈ s, w i * ‖f i‖ ^ 2 := by
  have he (i : ι) (hi : i ∈ s) : (w i : ℂ) * f i =
      (Real.sqrt (w i) : ℂ) * ((Real.sqrt (w i) : ℂ) * f i) := by
    rw [← mul_assoc, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (hw i hi)]
  rw [sum_congr rfl he]
  refine (cauchy_sum _ _ _).trans_eq ?_
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  congr 1
  · exact sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  · exact sum_congr rfl fun i hi => by rw [Real.sq_sqrt (hw i hi)]

theorem test_slices_le [NeZero q] {s : Finset ℕ} (hs : ∀ l ∈ s, Squarefree l)
    (Φ : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) (χ : DC q) :
    ‖test s sharp Φ X χ‖ ^ 2 ≤ (q : ℝ) / q.totient *
      ∑ a ∈ locals q, 1 / (a.totient : ℝ) * ‖test (slice s q a) sharp Φ X χ‖ ^ 2 := by
  rw [test_slices hs Φ hX, ← local_mass, bandMass]
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast] using
    weighted_cauchy (locals q) (fun a => 1 / (a.totient : ℝ)) (by intros; positivity)
      (fun a => test (slice s q a) sharp Φ X χ)

end
end PrimeVariance
