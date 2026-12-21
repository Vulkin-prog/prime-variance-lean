module

public import PrimeVariance.Phase
public import PrimeVariance.SieveNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A discrete amplification for separated rational frequencies

Take a common denominator L and a spacing parameter A. Replace each
frequency x by x + h/(AL) for 0 ≤ h < L. These frequencies have a
common period AL and are distinct modulo 1. In the first sixth of A,
the L translates reinforce the original exponential sum.
-/

open Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace PrimeVariance
namespace Grid
@[expose] public section

variable {ι : Type*} {A L : ℕ} {s : Finset ι} {x : ι → ℝ}

/-- The circular separation is tested against every integer translate. -/
def Separated (s : Finset ι) (x : ι → ℝ) (B : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ k : ℤ, 1 ≤ B * |x i - x j - k|

theorem Separated.mono {B C : ℝ} (h : Separated s x B) (hBC : B ≤ C) :
    Separated s x C :=
  fun i hi j hj hij k => (h i hi j hj hij k).trans
    (mul_le_mul_of_nonneg_right hBC (abs_nonneg _))

def shift (x : ι → ℝ) (N : ℕ) (u : ι × ℕ) : ℝ := x u.1 + (u.2 : ℝ) / N

theorem shift_grid (hA : 0 < A) (hL : 0 < L)
    (hx : ∀ i ∈ s, ∃ k : ℤ, (L : ℝ) * x i = k) :
    ∀ u ∈ s ×ˢ range L, ∃ k : ℤ, ((A * L : ℕ) : ℝ) * shift x (A * L) u = k := by
  rintro ⟨i,h⟩ hu
  obtain ⟨k,hk⟩ := hx i (mem_product.mp hu).1
  refine ⟨A * k + h, ?_⟩
  simp only [shift, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, ← hk]
  rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_assoc]

theorem shift_distinct (hA : 0 < A) (hL : 0 < L) (hs : Separated s x A) :
    ∀ u ∈ s ×ˢ range L, ∀ v ∈ s ×ˢ range L, ∀ k : ℤ,
      shift x (A * L) u - shift x (A * L) v = k → u = v := by
  rintro ⟨i,h⟩ hu ⟨j,l⟩ hv k he
  obtain ⟨hi,hh⟩ := mem_product.mp hu
  obtain ⟨hj,hl⟩ := mem_product.mp hv
  have hh' : (h : ℝ) < L := by exact_mod_cast mem_range.mp hh
  have hl' : (l : ℝ) < L := by exact_mod_cast mem_range.mp hl
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  simp only [shift, Nat.cast_mul] at he
  have he' : (A : ℝ) * (x i - x j - k) = ((l : ℝ) - h) / L := by
    rw [← he]
    field_simp
    ring
  have hb : (A : ℝ) * |x i - x j - k| < 1 := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) A), ← abs_mul, he', abs_div,
      abs_of_pos hL', div_lt_iff₀ hL', one_mul]
    exact abs_lt.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) l],
      by linarith [Nat.cast_nonneg (α := ℝ) h]⟩
  have hij : i = j := by
    by_contra hn
    exact hb.not_ge (hs i hi j hj hn k)
  subst j
  rw [sub_self, zero_sub, abs_neg] at hb
  have hk : |(k : ℝ)| < 1 := lt_of_le_of_lt (by simpa only [one_mul] using
    (mul_le_mul_of_nonneg_right hA' (abs_nonneg (k : ℝ)))) hb
  have hk' : |k| < 1 := by exact_mod_cast hk
  rw [abs_lt] at hk'
  have heq : k = 0 := by omega
  rw [heq, Int.cast_zero, sub_self, sub_zero, mul_zero] at he'
  have hlh : (l : ℝ) - h = 0 := (div_eq_zero_iff.mp he'.symm).resolve_right hL'.ne'
  have ht : h = l := by exact_mod_cast (sub_eq_zero.mp hlh).symm
  rw [ht]

/-- Short sum used to amplify the adjoint. -/
def multiplier (A L m : ℕ) : ℂ :=
  ∑ h ∈ range L, phase ((m : ℝ) * (h / ((A * L : ℕ) : ℝ)))

theorem multiplier_lower (hA : 0 < A) (hL : 0 < L) {m : ℕ} (hm : 6 * m ≤ A) :
    (L : ℝ) / 2 ≤ ‖multiplier A L m‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [multiplier, Complex.re_sum]
  have he : (L : ℝ) / 2 = ∑ _h ∈ range L, (1 : ℝ) / 2 := by
    rw [sum_const, card_range, nsmul_eq_mul]; ring
  rw [he]
  refine sum_le_sum fun h hh => phase_re_half (by positivity) ?_
  have h1 : (6 : ℝ) * m ≤ A := by exact_mod_cast hm
  have h2 : (h : ℝ) ≤ L := by exact_mod_cast (mem_range.mp hh).le
  rw [Nat.cast_mul, ← mul_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- Orthogonality after replication. -/
theorem replicated_energy (hA : 0 < A) (hL : 0 < L)
    (hx : ∀ i ∈ s, ∃ k : ℤ, (L : ℝ) * x i = k) (hs : Separated s x A)
    (b : ι → ℂ) :
    (∑ m ∈ range (A * L), ‖(∑ i ∈ s, b i * phase (m * x i)) * multiplier A L m‖ ^ 2)
      = ((A : ℝ) * L) * (L * ∑ i ∈ s, ‖b i‖ ^ 2) := by
  have h := phase_orthogonal (s ×ˢ range L) (shift x (A * L)) (A * L)
    (shift_grid hA hL hx) (shift_distinct hA hL hs) (fun u => b u.1)
  simp only [sum_product, shift, mul_add, phase_add, Nat.cast_mul, sum_const, card_range,
    nsmul_eq_mul, ← mul_assoc] at h
  simp only [multiplier, sum_mul, Nat.cast_mul]
  simp only [mul_sum]
  simp only [mul_sum] at h
  exact h

theorem short_transpose (hA : 0 < A) (hL : 0 < L)
    (hx : ∀ i ∈ s, ∃ k : ℤ, (L : ℝ) * x i = k) (hs : Separated s x A)
    (t : Finset ℕ) (ht : ∀ m ∈ t, 6 * m ≤ A) :
    SieveBound t s (fun m i => phase (m * x i)) (4 * A) := by
  intro b
  let f (m : ℕ) := ∑ i ∈ s, b i * phase (m * x i)
  have hsub : t ⊆ range (A * L) := by
    intro m hm
    exact mem_range.mpr (lt_of_lt_of_le (by have := ht m hm; omega : m < A)
      (Nat.le_mul_of_pos_right _ hL))
  have h₀ : (0 : ℝ) < (L / 2 : ℝ) ^ 2 := by positivity
  apply (mul_le_mul_iff_right₀ h₀).mp
  calc
    _ ≤ ∑ m ∈ t, ‖f m * multiplier A L m‖ ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun m hm => ?_
      rw [norm_mul, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (multiplier_lower hA hL (ht m hm)) 2) (sq_nonneg _)
    _ ≤ ∑ m ∈ range (A * L), ‖f m * multiplier A L m‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    _ = _ := by
      rw [replicated_energy hA hL hx hs b]
      ring

/-- Adjoint in the integer-frequency variable, allowing a translated interval. -/
theorem int_transpose (hA : 0 < A) (hL : 0 < L)
    (hx : ∀ i ∈ s, ∃ k : ℤ, (L : ℝ) * x i = k) (hs : Separated s x A)
    (t : Finset ℤ) (a : ℤ) (ht : ∀ m ∈ t, a ≤ m ∧ 6 * (m - a) ≤ A) :
    SieveBound t s (fun m i => phase (m * x i)) (4 * A) := by
  let f (m : ℤ) : ℕ := (m - a).toNat
  have hf (m : ℤ) (hm : m ∈ t) : (f m : ℤ) = m - a := Int.toNat_of_nonneg (by
    linarith [(ht m hm).1])
  have hi : Set.InjOn f t := by
    intro m hm n hn he
    have := congrArg (Nat.cast : ℕ → ℤ) he
    rw [hf m hm, hf n hn] at this
    linarith
  have ht' : ∀ n ∈ t.image f, 6 * n ≤ A := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    have h := (ht m hm).2
    rw [← hf m hm] at h
    exact_mod_cast h
  intro b
  have h := short_transpose hA hL hx hs (t.image f) ht' (fun i => b i * phase (a * x i))
  rw [sum_image hi] at h
  simp only [norm_mul, phase_norm, mul_one] at h
  refine le_of_eq_of_le (sum_congr rfl fun m hm => ?_) h
  have ee : (f m : ℝ) = (m : ℝ) - a := by exact_mod_cast hf m hm
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [ee, mul_assoc, ← phase_add, show a * x i + ((m : ℝ) - a) * x i = m * x i by ring]

/-- Additive large sieve with an explicit constant. -/
theorem additive {B M : ℝ} (hB : 0 ≤ B) (hM : 1 ≤ M) (hL : 0 < L)
    (hx : ∀ i ∈ s, ∃ k : ℤ, (L : ℝ) * x i = k) (hs : Separated s x B)
    (t : Finset ℤ) (a : ℤ) (ht : ∀ m ∈ t, a ≤ m ∧ (m : ℝ) ≤ a + M) :
    SieveBound s t (fun i m => phase (m * x i)) (28 * M + 4 * B) := by
  let A := ⌈6 * M + B⌉₊
  have h₁ : 6 * M + B ≤ (A : ℝ) := Nat.le_ceil _
  have h₂ : (A : ℝ) < 6 * M + B + 1 := Nat.ceil_lt_add_one (by linarith)
  have hA : 0 < A := by exact_mod_cast (by linarith : (0 : ℝ) < A)
  have ht' : ∀ m ∈ t, a ≤ m ∧ 6 * (m - a) ≤ A := by
    intro m hm
    refine ⟨(ht m hm).1, ?_⟩
    exact_mod_cast (by linarith [(ht m hm).2] : (6 : ℝ) * (m - (a : ℝ)) ≤ A)
  have h := int_transpose hA hL hx (hs.mono (by linarith)) t a ht'
  exact (h.transpose (by positivity)).mono (by linarith)

end
end Grid
end PrimeVariance
