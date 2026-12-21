module

public import PrimeVariance.SmoothMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The short sum paired with a polynomial (Lemma 5.1)

We keep the exact squared norm of the coefficients. The result is uniform
for all H > 0. For the long sum the scale after Poisson is q/H, which
can vary from row to row. No separation of this dependence is needed.
-/

open Finset
open scoped SchwartzMap FourierTransform ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section

/-- The factor K in §3 with both positive and negative integer arguments. -/
def Ksum (W : 𝓢(ℝ, ℂ)) (H : ℝ) {q : ℕ} (χ : DC q) : ℂ :=
  ∑' j : ℤ, conj (χ j) * W (j / H)

namespace Paired

theorem Ksum_eq (W : 𝓢(ℝ, ℂ)) (H : ℝ) {q : ℕ} (χ : DC q) :
    Ksum W H χ = Smooth.twisted W H χ⁻¹ := by
  simp only [Ksum, Smooth.twisted, Smooth.char_conj]

theorem short_eq (W : 𝓢(ℝ, ℂ)) (H : ℝ) {q : ℕ} (χ : DC q) :
    ‖Ksum W H χ‖ = ‖Smooth.twisted (Smooth.conjugate W) H χ‖ := by
  rw [← Complex.norm_conj (Ksum W H χ), Ksum_eq, Smooth.conj_twisted, inv_inv]

theorem long_eq (W : 𝓢(ℝ, ℂ)) {H : ℝ} (hH : 0 < H) {q : ℕ} [NeZero q]
    {χ : DC q} (hχ : χ.IsPrimitive) :
    ‖Ksum W H χ‖ ^ 2 = H ^ 2 / q * ‖Smooth.twisted (𝓕 W) (q / H) χ‖ ^ 2 := by
  rw [Ksum_eq, Smooth.norm_twisted_poisson W hH hχ.inv, inv_inv]

/-- The paired second moment for a general family with a polynomial sieve
and a common dyadic range of conductors. -/
theorem estimate_of_steps {W : 𝓢(ℝ, ℂ)} {A B δ : ℝ} (hB : 1 ≤ B)
    (hd : ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ B * (n : ℝ)^δ)
    (h₁ : TwoSteps (Smooth.conjugate W) A) (h₂ : TwoSteps (𝓕 W) A) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∀ {κ : Type*} {F : Finset κ} {q : κ → ℕ} [∀ u, NeZero (q u)]
      (χ : ∀ u, DC (q u)) {D T H N : ℝ} {s : Finset ℕ},
      PolynomialSieve F (fun u n => χ u n) D →
      (∀ u ∈ F, (χ u).IsPrimitive) → (∀ u ∈ F, q u ≠ 1) →
      0 < T → (∀ u ∈ F, T ≤ (q u : ℝ) ∧ (q u : ℝ) ≤ 2 * T) →
      0 < H → 1 ≤ N → Within s N → ∀ z : ℕ → ℂ,
      ∑ u ∈ F, ‖poly s z (fun n => χ u n) * Ksum W H (χ u)‖ ^ 2 ≤
        28 * B * ((2*A^2+2*A^2) + (2*A^2+2*A^2)) * (N * Real.sqrt T) ^ δ * mass s z * H * (N * Real.sqrt T + D) := by
  let C := 2*A^2+2*A^2
  have hC : 0 ≤ C := by unfold C; positivity
  have hB₀ : 0 < B := by linarith
  intro κ F q inst χ D T H N s hS hp hq hT hbound hH hN hs z
  have hn : 0 < N := by linarith
  have hD := hS.nonneg
  have hz := mass_nonneg s z
  have ht := Real.sqrt_pos.mpr hT
  let X := N * Real.sqrt T
  have hx : 0 < X := mul_pos hn ht
  have main (R : ℝ) (hr : 0 < R) (hle : R ≤ Real.sqrt T) (A : ℝ) (ha : 0 ≤ A)
      (hac : A ≤ C + C) :
      A * ((28 * (N * R) + 16 * D) * (B * X ^ δ * (mass s z * R))) ≤
        28 * B * (C + C) * X ^ δ * mass s z * R * (X + D) := by
    have hl : 28 * (N * R) + 16 * D ≤ 28 * (X + D) := by
      have : N * R ≤ X := mul_le_mul_of_nonneg_left hle hn.le
      linarith
    calc
      _ ≤ (C + C) * (28 * (X + D) * (B * X ^ δ * (mass s z * R))) := by
        exact mul_le_mul hac (mul_le_mul_of_nonneg_right hl (by positivity))
          (by positivity) (by positivity)
      _ = _ := by ring
  by_cases hshort : H ≤ Real.sqrt T
  · have hs' := variable_of_steps h₁ χ hS hq hN hs z hδ hδ₁ hB hd hH (show N * H ≤ X from
      mul_le_mul_of_nonneg_left hshort hn.le) (fun _ => H) (fun u _ => ⟨le_rfl, by linarith⟩)
    refine le_trans ?_ (hs'.trans (main H hH hshort C hC (by linarith)))
    exact le_of_eq (sum_congr rfl fun u _ => by rw [norm_mul, short_eq, norm_mul])
  · let R := T / H
    have hr : 0 < R := div_pos hT hH
    have hle : R ≤ Real.sqrt T := by
      rw [show R = T / H from rfl, div_le_iff₀ hH]
      exact (Real.mul_self_sqrt hT.le).symm.le.trans
        (mul_le_mul_of_nonneg_left (le_of_not_ge hshort) ht.le)
    have hsc (u : κ) (hu : u ∈ F) : R ≤ (q u : ℝ) / H ∧ (q u : ℝ) / H ≤ 2 * R := by
      obtain ⟨h₁,h₂⟩ := hbound u hu
      unfold R
      rw [← mul_div_assoc]
      exact ⟨div_le_div_of_nonneg_right h₁ hH.le, div_le_div_of_nonneg_right h₂ hH.le⟩
    have hs' := variable_of_steps h₂ χ hS hq hN hs z hδ hδ₁ hB hd hr
      (show N * R ≤ X from mul_le_mul_of_nonneg_left hle hn.le)
        (fun u => (q u : ℝ) / H) hsc
    have hhi := hs'.trans (main R hr hle C hC (by linarith))
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hhi (show 0 ≤ H ^ 2 / T by positivity)).trans_eq ?_)
    · rw [mul_sum]
      refine sum_le_sum fun u hu => ?_
      rw [norm_mul, mul_pow, long_eq W hH (hp u hu), norm_mul, mul_pow, mul_left_comm (H ^ 2 / T)]
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg H) hT (hbound u hu).1
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)) (sq_nonneg _)
    · unfold R X
      field_simp
      unfold C
      ring

/-- The paired second moment for a general family with a polynomial sieve
and a common dyadic range of conductors. -/
theorem estimate (W : 𝓢(ℝ, ℂ)) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : Type*} {F : Finset κ} {q : κ → ℕ} [∀ u, NeZero (q u)]
      (χ : ∀ u, DC (q u)) {D T H N : ℝ} {s : Finset ℕ},
      PolynomialSieve F (fun u n => χ u n) D →
      (∀ u ∈ F, (χ u).IsPrimitive) → (∀ u ∈ F, q u ≠ 1) →
      0 < T → (∀ u ∈ F, T ≤ (q u : ℝ) ∧ (q u : ℝ) ≤ 2 * T) →
      0 < H → 1 ≤ N → Within s N → ∀ z : ℕ → ℂ,
      ∑ u ∈ F, ‖poly s z (fun n => χ u n) * Ksum W H (χ u)‖ ^ 2 ≤
        C * (N * Real.sqrt T) ^ δ * mass s z * H * (N * Real.sqrt T + D) := by
  obtain ⟨B,hB,hd⟩ := divisor_bound hδ
  obtain ⟨A,hA,h⟩ := two_steps (Smooth.conjugate W)
  obtain ⟨A',hA',h'⟩ := two_steps (𝓕 W)
  have hB₀ : 0 < B := by linarith
  exact ⟨_,by positivity,estimate_of_steps (A := A+A') hB hd
    (h.mono (by linarith)) (h'.mono (by linarith)) hδ hδ₁⟩

end Paired

/-- Lemma 5.1, with the subpower loss explicit and the squared coefficient
norm in place of its upper estimate. Here the product parameter is Sa. -/
theorem lemma_5_1 (W : 𝓢(ℝ, ℂ)) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] (s : ι → ℕ) [∀ i, NeZero (s i)]
      {S : ℝ}, 0 < S → Function.Injective s → (∀ i, S ≤ (s i : ℝ) ∧ (s i : ℝ) ≤ 2 * S) →
      ∀ {a e : ℕ} [NeZero a] [NeZero e], a ∣ e →
      ∀ F : Finset (LargeSieve.Characters (fun i => s i * a)),
      (∀ u ∈ F, s u.1 * a ≠ 1) → ∀ {H N : ℝ} {t : Finset ℕ},
      0 < H → 1 ≤ N → Within t N → ∀ z : ℕ → ℂ,
      ∑ u ∈ F, ‖poly t z (LargeSieve.values (fun i => s i * a) u) * Ksum W H u.2.val‖ ^ 2 ≤
        C * (N * Real.sqrt (S * a)) ^ δ * mass t z * H * (N * Real.sqrt (S * a) + S ^ 2 * e) := by
  obtain ⟨C,hC,h⟩ := Paired.estimate W hδ hδ₁
  refine ⟨C,hC,?_⟩
  intro ι _ s _ S hS hs hsS a e _ _ ha F hq H N t hH hN ht z
  have ha0 := NeZero.pos a
  have hSieve := fixedFactor_sieve s hs hS.le (fun i => (hsS i).2) ha F
  refine h (q := fun u : LargeSieve.Characters (fun i => s i * a) => s u.1 * a)
    (fun u => u.2.val) hSieve (fun u _ => (mem_primitive _).mp u.2.property)
    hq (by positivity) ?_ hH hN ht z
  intro u _
  rw [Nat.cast_mul, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (hsS u.1).1 (by positivity),
    mul_le_mul_of_nonneg_right (hsS u.1).2 (by positivity)⟩

end
end PrimeVariance
