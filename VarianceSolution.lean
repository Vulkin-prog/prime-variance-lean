module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.MellinTransform
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import PrimeResults

/-! # Lower bounds for the variance of primes at individual moduli

All limits are uniform in the parameters quantified after the limit variable.
A parity flag of true selects even characters and false selects odd characters.
The windows impose the zero extensions of the weights at sampled points.
-/

open Filter Finset ArithmeticFunction
open scoped Real SchwartzMap Classical ComplexConjugate Moebius
noncomputable section
namespace PrimeVariance.Registration
@[expose] public section

variable {q k : ℕ} {δ ε ν θ κ : ℝ} {f : ℝ → ℂ} {w Φ : 𝓢(ℝ, ℂ)}

/-- Reduced residue class sum up to the real endpoint X. -/
def psi (q : ℕ) (X : ℝ) (a : (ZMod q)ˣ) :=
  ∑ n ∈ Icc 1 ⌊X⌋₊, if (n : ZMod q) = a.val then Λ n else 0

/-- Empirical centre, followed by the unnormalised sum of squares. -/
def V (q : ℕ) [NeZero q] (X : ℝ) : ℝ :=
  let c := (∑ n ∈ Icc 1 ⌊X⌋₊, if n.Coprime q then Λ n else 0) / q.totient
  ∑ a, (psi q X a - c)^2

/-- Theorem 1.1 at every individual modulus, for both centres. -/
theorem individual (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, ∀ [NeZero q], X^(2/3+δ) ≤ (q:ℝ) → (q:ℝ) ≤ X →
      let M := X * Real.log ((q:ℝ)^(3/2:ℝ)/X) - ε * X * Real.log X
      M ≤ V q X ∧ M ≤ ∑ a, (psi q X a - X/q.totient)^2 := theorem_1_1 δ ε hδ hε

/-- Complex Dirichlet characters, evaluated by zero off the units. -/
abbrev CharMod (q : ℕ) := DirichletCharacter ℂ q

/-- The characters of exact conductor q and specified parity. -/
def family (q : ℕ) (even : Bool) : Finset (CharMod q) :=
  (univ.filter DirichletCharacter.IsPrimitive).filter (fun χ => χ (-1) = if even then 1 else -1)

/-- Probability average in one family. -/
def avg (q : ℕ) (even : Bool) (g : CharMod q → ℝ) :=
  (∑ χ ∈ family q even, g χ) / (family q even).card

/-- Squared Lebesgue norm on the support interval. -/
def energy (J : ℝ) (f : ℝ → ℂ) := ∫ t in Set.Ioc 0 J, ‖f t‖^2

/-- Positive integers in (x,x+Z] for x nonnegative. -/
def window (x Z : ℝ) := Ioc ⌊x⌋₊ ⌊x+Z⌋₊

/-- The prime weight in a window with origin x and scale Z. -/
def weight (f : ℝ → ℂ) (x Z : ℝ) (n : ℕ) := (Λ n : ℂ) * f ((n-x)/Z)

/-- Twisted von Mangoldt sum with f sampled on (0,2]. -/
def A (f : ℝ → ℂ) (X : ℝ) (χ : CharMod q) :=
  ∑ n ∈ window 0 (2*X), weight f 0 X n * χ n

/-- Theorem 1.2 for each primitive parity family. -/
theorem primitiveParity (hf : BoundedVariationOn f (Set.Icc 0 2)) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, X^(2/3+δ) ≤ (q:ℝ) → (q:ℝ) ≤ X → q%4 ≠ 2 →
      ∀ even, X * (energy 2 f * Real.log ((q:ℝ)^(3/2:ℝ)/X) - ε * Real.log X) ≤
        avg q even (fun χ => ‖A f X χ‖^2) := by
  filter_upwards [theorem_1_2 hf δ ε hδ hε] with X h q hlo hhi hq even
  cases even
  · exact h hlo hhi hq .odd
  · exact h hlo hhi hq .even

/-- Admissible modulus and band scales for Theorem 1.3. -/
def Scales (X Q P δ : ℝ) := X^(1/2+δ) ≤ Q ∧ Q ≤ X ∧ X/Q*X^δ ≤ P ∧ P ≤ X^(1/2-δ)

/-- Exponent in the direct argument. -/
def directPower (v : ℝ) := max (2*v-1/2) (4*v-6/5)

/-- Equation for the parameter in the density bound of Theorem 1.3. -/
def Tau (v τ : ℝ) := τ ∈ Set.Icc (2/3:ℝ) (4/5) ∧ τ + (6*(1-τ)/(2-τ)-1/2)*v = 1

/-- F is at most the published exponent E throughout the range and smaller in its interior. -/
theorem compareExponents {v : ℝ} (hl : 1/3 ≤ v) (hu : v ≤ 2/5) :
    (∃! τ, Tau v τ) ∧ ∀ τ, Tau v τ →
      directPower v ≤ 3/2*v + τ - 1 ∧ (1/3 < v → v < 2/5 → directPower v < 3/2*v + τ - 1) := by
  refine ⟨Mixed.Exc.unique_tau hl hu, fun τ ht => ?_⟩
  exact ⟨Sift.linear_le hl hu ht, fun ha hb => Sift.linear_lt ha hb ht⟩

/-- The linear count and the improved exponent F(v) from the direct proof. -/
def Few (E : Finset ℕ) (X P ν : ℝ) :=
  (E.card:ℝ) ≤ P*X^ν ∧ ∀ v : ℝ, 1/3 ≤ v → P ≤ X^v →
    (E.card:ℝ) ≤ X^(directPower v+ν)

/-- Simultaneous variance bounds throughout the tail outside one exceptional set. -/
def Outside (E : Finset ℕ) (f : ℝ → ℂ) (X Q P ε : ℝ) :=
  ∀ {q : ℕ}, ∀ [NeZero q], Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
    X*(Real.log (P*Q/X) - ε*Real.log X) ≤ V q X ∧
    (q%4 ≠ 2 → ∀ even, X*(energy 2 f * Real.log (P*Q/X) - ε*Real.log X) ≤
      avg q even (fun χ => ‖A f X χ‖^2))

/-- Theorem 1.3 on the full tail, with independent losses in the two estimates. -/
theorem exceptions (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hδ : 0 < δ) (hε : 0 < ε) (hν : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Scales X Q P δ →
      ∃ E, Few E X P ν ∧ Outside E f X Q P ε := by
  filter_upwards [Sift.theorem_1_3 hf hδ hε hν, eventually_gt_atTop (1:ℝ)] with X h hx Q P s
  have r : Mixed.Exc.Scales X Q P δ := ⟨hx.le, hδ, s.1, s.2.1, s.2.2.1, s.2.2.2⟩
  obtain ⟨E, hE, hq⟩ := h r
  refine ⟨E, ⟨hE.first r.Xpos, fun _ hv hp => hE.improved hx (zero_lt_one.trans_le r.Pone) hv hp⟩, ?_⟩
  intro q hq₀ hl hu ho
  obtain ⟨hV, _, ha⟩ := hq hl hu ho
  refine ⟨hV, fun hpar even => ?_⟩
  cases even
  · exact ha hpar .odd
  · exact ha hpar .even

/-- A second count, using the verified Dirichlet nonvanishing theorem. -/
theorem smallerSet (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hδ : 0 < δ) (hε : 0 < ε) (hν : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, ∀ {Q P : ℝ}, Scales X Q P δ →
      ∃ E : Finset ℕ, (E.card:ℝ) ≤ X^ν*(1+P^2/Q) ∧ Outside E f X Q P ε := by
  filter_upwards [theorem_1_3 hf δ ε ν hδ hε hν, eventually_ge_atTop (1:ℝ)] with X h hx Q P s
  obtain ⟨E, hE, hq⟩ := h (Q := Q) (P := P) ⟨hx, hδ, s.1, s.2.1, s.2.2.1, s.2.2.2⟩
  refine ⟨E, hE.bound, ?_⟩
  intro q hq₀ hl hu ho
  obtain ⟨hV, _, ha⟩ := hq hl hu ho
  refine ⟨hV, fun hpar even => ?_⟩
  cases even
  · exact ha hpar .odd
  · exact ha hpar .even

/-- Corollary 1.4 by the direct argument. -/
theorem nearThreshold {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ η c : ℝ, 0 < η ∧ 0 < c ∧ ∀ᶠ X : ℝ in atTop, ∃ E : Finset ℕ, (E.card:ℝ) ≤ X^(1/6+ξ) ∧
      ∀ {q : ℕ}, ∀ [NeZero q], X^(2/3-η) ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
        c*X*Real.log X ≤ V q X := Sift.corollary_1_4 hξ

/-- Prescribe the coefficient c on the whole tail with exception exponent r. -/
def Rate (η c r : ℝ) :=
  ∀ ν : ℝ, 0 < ν → ∀ᶠ X : ℝ in atTop, ∃ E : Finset ℕ, (E.card:ℝ) ≤ X^(r+ν) ∧
    ∀ {q : ℕ}, ∀ [NeZero q], X^(2/3-η) ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
      c * X * Real.log X ≤ V q X

/-- The direct argument permits a prescribed coefficient throughout this triangle. -/
theorem directRate {η c : ℝ} (hh : 0 ≤ η) (hc : 0 < c) (hs : η+c < 1/6) :
    Rate η c (min (1/3+(η+c)) (max (1/6+2*(η+c)) (2/15+4*(η+c)))) := Tradeoff.direct hh hc hs

/-- Nonvanishing gives exponent 3η + 2c, arbitrarily small for suitable positive η and c. -/
theorem improvedRate {η c : ℝ} (hh : 0 ≤ η) (hc : 0 < c) (hs : η+c < 1/6) :
    Rate η c (3*η+2*c) := prescribed_rate hh hc hs

/-- The two short interval variances with a common lower bound. -/
def Short (q : ℕ) [NeZero q] (f : ℝ → ℂ) (x Z M : ℝ) :=
  let d := fun a : (ZMod q)ˣ => ∑ n ∈ window x Z,
    if (n : ZMod q) = a.val then weight f x Z n else 0
  M ≤ ∑ a, ‖d a - (∑ b, d b)/q.totient‖^2 ∧
    (q%4 ≠ 2 → ∀ even, M ≤ avg q even (fun χ => ‖∑ n ∈ window x Z,
      weight f x Z n * χ n‖^2))

/-- Theorem 1.5 for an interval with prescribed endpoints. -/
theorem shortIntervals (hf : BoundedVariationOn f (Set.Icc 0 1)) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (Z : ℝ) (q : ℕ) [NeZero q],
      let R := max (X^(3/5:ℝ)) ((X*Z)^(1/3:ℝ))
      R*X^δ ≤ (q:ℝ) → (q:ℝ) ≤ Z → Z ≤ X →
      Short q f X Z (Z*(energy 1 f * Real.log (q/R) - ε * Real.log X)) := by
  filter_upwards [theorem_1_5 hf δ ε hδ hε] with X h Z q hq R hl hu hz
  obtain ⟨hv, ha⟩ := h Z q hl hu hz
  refine ⟨hv, fun hpar even => ?_⟩
  cases even
  · exact ha hpar .odd
  · exact ha hpar .even

/-- Extension to every origin in the ambient interval, with a larger logarithmic width. -/
theorem movingIntervals (hf : BoundedVariationOn f (Set.Icc 0 1)) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (x Z : ℝ) (q : ℕ) [NeZero q], 0 ≤ x → x+Z ≤ 2*X →
      let R := (X*Z)^(1/3:ℝ)
      R*X^δ ≤ (q:ℝ) → (q:ℝ) ≤ Z → Z ≤ X →
      Short q f x Z (Z*(energy 1 f * (3/2 * Real.log (q/R)) - ε * Real.log X)) := by
  filter_upwards [moving_intervals hf δ ε hδ hε] with X h x Z q hq hx he R hl hu hz
  obtain ⟨hv, ha⟩ := h x Z q hx he hl hu hz
  refine ⟨hv, fun hpar even => ?_⟩
  cases even
  · exact ha hpar .odd
  · exact ha hpar .even

/-- Smooth cutoff vanishing off the indicated interval. -/
def Cut (Φ : 𝓢(ℝ, ℂ)) (J : ℝ) := ∀ t, Φ t ≠ 0 → t ∈ Set.Ioc 0 J

/-- Squarefree integers in the closed interval. -/
def band (Y P : ℝ) := (Icc ⌈Y⌉₊ ⌊P⌋₊).filter Squarefree

/-- Möbius divided by Euler's totient. -/
def sharp (d : ℕ) := (moebius d : ℂ)/d.totient

/-- Ramanujan sum in divisor form. -/
def ram (l : ℕ) (n : ℤ) := ∑ d ∈ l.divisors with d ∣ n.natAbs, (d:ℂ) * moebius (l/d)

/-- Smooth test times the finite Ramanujan polynomial. -/
def test (I : Finset ℕ) (b : ℕ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (X : ℝ) (n : ℤ) :=
  Φ (n/X) * ∑ d ∈ I, b d * ram d n

/-- Character transform of the test. -/
def B (I : Finset ℕ) (b : ℕ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (X : ℝ) (χ : CharMod q) :=
  ∑' n : ℤ, test I b Φ X n * χ n

/-- Squarefree coefficient support and pointwise bound. -/
def Supported (I : Finset ℕ) (b : ℕ → ℂ) (X Y P : ℝ) :=
  ∀ d ∈ I, Squarefree d ∧ Y ≤ (d:ℝ) ∧ (d:ℝ) ≤ P ∧ ‖b d‖ ≤ (Real.log X)^3/d

/-- The mixed moment after removal of its exact diagonal. -/
def residual (f : ℝ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (X : ℝ) (I : Finset ℕ) (b : ℕ → ℂ) (q : ℕ) (even : Bool) :=
  let D := ∑ n ∈ window 0 (2*X), weight f 0 X n * conj (test I b Φ X n)
  ‖(∑ χ ∈ family q even, A f X χ * conj (B I b Φ X χ)) / q - ((family q even).card:ℂ)/q * D‖

/-- Proposition 2.1 with any saving below one sixteenth of the margin. -/
theorem mixedMoment (hf : BoundedVariationOn f (Set.Icc 0 2)) (hΦ : Cut Φ 2)
    (hδ : 0 < δ) (hκ : κ < δ/16) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ X → ∀ {Y P : ℝ},
      X/q * X^δ ≤ Y → Y ≤ P → P ≤ √q * X^(-δ) → ∀ {I b}, Supported I b X Y P →
        ∀ even, residual f Φ X I b q even ≤ X^(1-κ) := by
  filter_upwards [Vaughan.proposition_2_1 hf hΦ hδ hκ] with X h q hq hx Y P hl ho hu I b hi even
  have hs : Mixed.Support I b Y P ((Real.log X)^3) :=
    ⟨fun i a => (hi i a).1, fun i a => (hi i a).2.1,
     fun i a => (hi i a).2.2.1, fun i a => (hi i a).2.2.2⟩
  cases even
  · simpa only [residual, Mixed.diagonal, Mixed.testAt, Mixed.translate, sub_zero, test] using!
      h hq hx hl ho hu hs .odd
  · simpa only [residual, Mixed.diagonal, Mixed.testAt, Mixed.translate, sub_zero, test] using!
      h hq hx hl ho hu hs .even

/-- Proposition 2.2 on the wider band, with the exact sharp mass. -/
theorem testCost (hΦ : Cut Φ 2) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ even, ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ X → q%4 ≠ 2 →
      ∀ {Y P : ℝ}, X/q * X^δ ≤ Y → Y ≤ P → P ≤ √X * X^(-δ) →
        avg q even (fun χ => ‖B (band Y P) sharp Φ X χ‖^2) ≤
          X * (∑ d ∈ band Y P, 1/(d.totient:ℝ)) * (∫ t, ‖Φ t‖^2) + ε * X * Real.log X := by
  have h0 : ∀ t ≤ 0, Φ t = 0 := fun t ht => by
    by_contra hn
    exact (hΦ t hn).1.not_ge ht
  filter_upwards [proposition_2_2 Φ h0 hδ hε] with X h even q hq hx hp Y P hl ho hu
  cases even
  · exact h .odd hq hx hp hl ho hu
  · exact h .even hq hx hp hl ho hu

/-- Conductor index and primitive character at a multiple of a. -/
abbrev Rows {ι : Type*} (s : ι → ℕ) (a : ℕ) :=
  Σ i : ι, ↥((univ : Finset (CharMod (s i*a))).filter DirichletCharacter.IsPrimitive)

/-- Squared operator norm bound on a finite matrix. -/
def Sieve {ι ι' : Type*} (F : Finset ι) (I : Finset ι') (K : ι → ι' → ℂ) (C : ℝ) :=
  ∀ z : ι' → ℂ, ∑ i ∈ F, ‖∑ j ∈ I, z j * K i j‖^2 ≤ C * ∑ j ∈ I, ‖z j‖^2

/-- Lemma 4.1 with the same explicit constant for the adjoint. -/
theorem fixedFactor {ι : Type*} [Fintype ι] (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hs : Function.Injective s) {S : ℝ} (hS : 0 ≤ S) (hu : ∀ i, (s i:ℝ) ≤ 2*S)
    {a e : ℕ} [NeZero a] [NeZero e] (ha : a ∣ e) (F : Finset (Rows s a))
    {M : ℝ} (hM : 1 ≤ M) (I : Finset ℤ) (b : ℤ)
    (hi : ∀ m ∈ I, b ≤ m ∧ (m:ℝ) ≤ b+M) :
    Sieve F I (fun u m => u.2.val m) (28*M + 16*S^2*e) ∧
    Sieve I F (fun m u => conj (u.2.val m)) (28*M + 16*S^2*e) := lemma_4_1 s hs hS hu ha F hM I b hi

/-- Lemma 5.1 in squared form, with the coefficient norm retained. -/
theorem paired (W : 𝓢(ℝ, ℂ)) (hδ : 0 < δ) (hd : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] (s : ι → ℕ) [∀ i, NeZero (s i)]
      {S : ℝ}, 0 < S → Function.Injective s → (∀ i, S ≤ (s i:ℝ) ∧ (s i:ℝ) ≤ 2*S) →
      ∀ {a e : ℕ} [NeZero a] [NeZero e], a ∣ e → ∀ F : Finset (Rows s a),
      (∀ u ∈ F, s u.1*a ≠ 1) → ∀ {H N : ℝ} {I : Finset ℕ},
      0 < H → 1 ≤ N → (∀ n ∈ I, 0 < n ∧ (n:ℝ) ≤ N) → ∀ z : ℕ → ℂ,
      ∑ u ∈ F, ‖(∑ n ∈ I, z n * u.2.val n) * (∑' j : ℤ, conj (u.2.val j) * W (j/H))‖^2 ≤
        C * (N * √(S*a))^δ * (∑ n ∈ I, ‖z n‖^2) * H * (N * √(S*a) + S^2*e) := lemma_5_1 W hδ hd

/-- Lemma 6.1 for distinct fractions, including nonemptiness of the families. -/
theorem fractions (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, q%4 ≠ 2 → ∀ even, 0 < (family q even).card ∧
    ∀ {ι : Type*} [Fintype ι] {U J : ℝ}, 0 < U → 0 < J → ∀ u j : ι → ℕ,
      (∀ i, 0 < u i ∧ 0 < j i ∧ (u i:ℝ) ≤ U ∧ (j i:ℝ) ≤ J ∧
        (u i).Coprime q ∧ (j i).Coprime q) →
      (∀ i l, i ≠ l → u i*j l ≠ j i*u l) → ∀ c : ι → ℂ,
        |avg q even (fun χ => ‖∑ i, c i * (χ (u i) * conj (χ (j i)))‖^2) - ∑ i, ‖c i‖^2| ≤
          U * J * (q:ℝ)^(-1+ε) * ∑ i, ‖c i‖^2 := by
  filter_upwards [lemma_6_1 hε] with q h hq even
  let σ : PrimeVariance.Sign := if even then .even else .odd
  obtain ⟨hc, he⟩ := h hq σ
  refine ⟨?_, ?_⟩
  · cases even <;> exact hc
  intro ι _ U J hu hj u j g hd c
  let B : FractionBox ι q U J :=
    ⟨u, j, fun i => (g i).1, fun i => (g i).2.1, fun i => (g i).2.2.1,
     fun i => (g i).2.2.2.1, fun i => (g i).2.2.2.2.1, fun i => (g i).2.2.2.2.2, hd⟩
  cases even <;> exact he hu hj B c

/-- A nontrivial zero counted with its order of vanishing. Mathlib uses dx/x in the Mellin transform. -/
def zeroTerm [NeZero q] (χ : CharMod q) (f : ℝ → ℂ) (X : ℝ)
    (ρ : {z : ℂ // χ.LFunction z = 0 ∧ 0 < z.re ∧ z.re < 1}) : ℂ :=
  ((analyticOrderAt χ.LFunction ρ).toNat : ℂ) * (mellin f ρ * (X:ℂ)^((ρ:ℂ)-1/2))

/-- Equation (7.3), summability and the lower bound for each primitive parity family. -/
theorem spectral (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hp : tsupport f ⊆ Set.Ioi 0)
    (hδ : 0 < δ) (hd : δ < 1/2) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], q%4 ≠ 2 → ∀ u : ℝ, 1 ≤ u → u ≤ 3/2-δ →
    (∀ χ : CharMod q, χ.IsPrimitive → Summable (zeroTerm χ f ((q:ℝ)^u))) ∧
    ∀ even, ((3/2-u)*(∫ t : ℝ, ‖f t‖^2)-ε)*Real.log q ≤
      avg q even (fun χ => ‖∑' ρ, zeroTerm χ f ((q:ℝ)^u) ρ‖^2) := by
  filter_upwards [Spectral.lower hf hc hp hδ hd hε] with q h hq h4 u hu hu'
  obtain ⟨hs,hm⟩ := h h4 u hu hu'
  refine ⟨hs,fun even => ?_⟩
  cases even
  · exact hm .odd
  · exact hm .even

/-- Proposition 8.1. The exceptional set can depend on the coefficient sequence. -/
theorem mixedExceptions (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hΦ : Cut Φ 2) (hθ : 0 < θ) (hν : 0 < ν) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ X : ℝ in atTop, ∀ {δ Q P : ℝ}, θ ≤ δ → Scales X Q P δ →
      ∀ {I b}, Supported I b X (X/Q * X^θ) P →
      ∃ E, Few E X P ν ∧ ∀ {q : ℕ}, Q ≤ (q:ℝ) → (q:ℝ) ≤ X → q ∉ E →
        ∀ even, residual f Φ X I b q even ≤ X^(1-r) := by
  obtain ⟨hpos, h⟩ := Sift.proposition_8_1 hf hΦ hθ hν
  refine ⟨_, hpos, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1:ℝ)] with X hh hx d Q P hd s I b hi
  have r : Mixed.Exc.Scales X Q P d :=
    ⟨hx.le, hθ.trans_le hd, s.1, s.2.1, s.2.2.1, s.2.2.2⟩
  have hs : Mixed.Support I b (X/Q * X^θ) P ((Real.log X)^3) :=
    ⟨fun i a => (hi i a).1, fun i a => (hi i a).2.1,
     fun i a => (hi i a).2.2.1, fun i a => (hi i a).2.2.2⟩
  obtain ⟨E, hE, hq⟩ := hh hd r hs
  have hp := zero_lt_one.trans_le r.Pone
  refine ⟨E, ⟨hE.first r.Xpos, fun _ hv hv' => hE.improved hx hp hv hv'⟩, ?_⟩
  intro q hl hu ho even
  cases even
  · simpa only [residual, Mixed.diagonal, Mixed.testAt, Mixed.translate, sub_zero, test] using!
      hq hl hu ho .odd
  · simpa only [residual, Mixed.diagonal, Mixed.testAt, Mixed.translate, sub_zero, test] using!
      hq hl hu ho .even

/-- Lemma 10.1 with the weight dependence given by the value at zero and the variation. -/
theorem hybrid (hf : BoundedVariationOn f (Set.Icc 0 1)) (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ {Z : ℝ}, 1 ≤ Z → Z ≤ X → ∀ {S : ℝ}, 0 ≤ S →
      ∀ {a : ℕ}, 0 < a → S*a ≤ X^2 → ∀ {I : Finset ℕ}, (∀ i ∈ I, 0 < i ∧ (i:ℝ) ≤ 2*S) →
      (∀ i ∈ I, S ≤ (i:ℝ)) → ∀ F : ∀ i, Finset (CharMod (i*a)),
      (∀ i ∈ I, ∀ χ ∈ F i, χ.IsPrimitive ∧ χ ≠ 1) →
      let D := S^2*a
      ∑ i ∈ I, ∑ χ ∈ F i, ‖∑ n ∈ window X Z, weight f X Z n * χ n‖ ≤
        4 * (‖f 0‖ + (eVariationOn f (Set.Icc 0 1)).toReal) * X^δ *
          (D*√X + √D * X^((4:ℝ)/5) * √(Z/X) + Z) := Height.lemma_10_1 hf hδ

/-- The height h_k at the logarithmic position of q. -/
def height (k q : ℕ) (X : ℝ) :=
  ((1 + 1/(k:ℝ)) * (Real.log q / Real.log X) - 1)/2

/-- Theorem 12.1 for every fixed integer k at least two. -/
theorem fractional (hk : 2 ≤ k) (hf : BoundedVariationOn f (Set.Icc 0 2))
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ}, (q:ℝ) ≤ X → q%4 ≠ 2 → δ ≤ height k q X → ∀ even,
      let p := (2*k:ℝ)/(2*k-1)
      let r := (k.factorial:ℝ)^(((2*k:ℕ):ℝ)⁻¹)
      √(X * Real.log X) * (√(height k q X)/r * √(energy 2 f) - ε) ≤
        (avg q even (fun χ => ‖A f X χ‖^p))^(1/p) := by
  filter_upwards [theorem_12_1 hk hf δ ε hδ hε] with X h q hu hp hg even
  cases even
  · exact h hu hp hg .odd
  · exact h hu hp hg .even

/-- Corollary 12.2 over a block of conductors, including the number of large values. -/
theorem firstMoment (hf : BoundedVariationOn f (Set.Icc 0 2)) (he : 0 < energy 2 f) (hδ : 0 < δ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ {Q : ℝ},
      X^(2/3+δ) ≤ Q → Q ≤ X/2 → ∀ even,
      let L := √(X * Real.log X)
      let total := ∑ q ∈ window Q Q, ∑ χ ∈ family q even, ‖A f X χ‖
      let F := (window Q Q).sigma (family · even)
      c * L ≤ total / Q^2 ∧ total / Q^2 ≤ C * L ∧
        c * Q^2 ≤ ((F.filter (fun i => c * L ≤ ‖A f X i.2‖)).card:ℝ) := by
  obtain ⟨c, C, hc, hC, h⟩ := corollary_12_2 hf he δ hδ
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [h] with X hh Q hl hu even
  cases even
  · exact hh hl hu .odd
  · exact hh hl hu .even

/-- Proposition 12.3 for every fixed even moment of the smooth test. -/
theorem evenMoment (hk : 0 < k) (C : ℝ) (hδ : 0 < δ)
    (hw : Cut w 1) (hΦ : Cut Φ 2) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ (q : ℕ) (H : ℝ), 0 < q → q%4 ≠ 2 → (q:ℝ) ≤ X →
      let Y := X/q
      let P := Y * Real.exp H
      (Real.log X)^δ ≤ H → Real.log Y ≤ C*H → (P^2/Y)^k ≤ q * X^(-δ) → ∀ even,
      let b := fun l => sharp l * w ((Real.log l - Real.log Y)/H)
      |avg q even (fun χ => ‖B (band Y P) b Φ X χ‖^(2*k)) / (X*H)^k -
        (k.factorial:ℝ) * ((∫ t, ‖w t‖^2) * (∫ t, ‖Φ t‖^2))^k| < ε := by
  filter_upwards [Gaussian.proposition_12_3 hk C hδ hw hΦ hε]
    with X h q H hq hp hu Y P hl hlog hg even
  have ha : Gaussian.Admissible k q X H C δ := ⟨hq, hp, hu, hl, hlog, hg⟩
  cases even
  · exact h q H ha .odd
  · exact h q H ha .even

end
end PrimeVariance.Registration
