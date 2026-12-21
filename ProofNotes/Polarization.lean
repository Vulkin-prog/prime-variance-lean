module

public import ProofNotes.LowerSlice
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polarization over intersections of squarefree slices -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section
namespace BandOverlap

open Smooth Cost

variable {X Y K E D P L U J : ℝ} {a b d p q : ℕ} {σ : Sign} {s t : Finset ℕ}

variable {Φ : 𝓢(ℝ, ℂ)} {R : ℝ}

def cross (q : ℕ) [NeZero q] (σ : Sign) (Φ : 𝓢(ℝ, ℂ)) (X : ℝ)
    (s t : Finset ℕ) :=
  mean q σ (fun χ => (test s sharp Φ X χ * conj (test t sharp Φ X χ)).re) / X

theorem expand_sq (q : ℕ) (u : ℕ → ℂ) :
    ‖∑ a ∈ locals q, 1 / (a.totient : ℂ) * u a‖^2 =
      pairsum q (fun a b => (u a * conj (u b)).re) := by
  rw [Complex.sq_norm,← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj]
  have hw (a : ℕ) : 1 / (a.totient : ℂ) = (wt a : ℂ) := by simp [wt]
  simp only [hw,pairsum,volume,map_sum,map_mul,Complex.conj_ofReal,sum_mul,
    mul_sum,Complex.re_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem mean_volume (q : ℕ) (σ : Sign) (g : DC q → ℕ → ℝ) :
    mean q σ (fun χ => volume q (g χ)) / X =
      volume q (fun a => mean q σ (fun χ => g χ a) / X) := by
  simp only [volume,mean_sum,mean_mul,sum_div,mul_div_assoc]

theorem quadratic_eq [NeZero q] (hX : 0 < X) (hs : ∀ l ∈ s, Squarefree l) :
    quadratic q σ Φ X s = pairsum q
      (fun a b => cross q σ Φ X (slice s q a) (slice s q b)) := by
  have he (χ : DC q) : ‖test s sharp Φ X χ‖ ^ 2 = pairsum q (fun a b =>
      (test (slice s q a) sharp Φ X χ * conj (test (slice s q b) sharp Φ X χ)).re) := by
    rw [test_slices hs Φ hX χ]
    exact expand_sq q fun a => test (slice s q a) sharp Φ X χ
  simp only [quadratic,he,pairsum,mean_volume,cross]

theorem split_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (s t : Finset ℕ) :
    ∑ d ∈ s \ t, f d + ∑ d ∈ s ∩ t, f d = ∑ d ∈ s, f d := by
  have hi : s \ (s ∩ t) = s \ t := by ext; simp
  rw [← hi]
  exact sum_sdiff inter_subset_left

theorem polar_sq (x y z : ℂ) :
    2 * (x * conj y).re =
      ‖x+y-z‖^2 + ‖z‖^2 - ‖x-z‖^2 - ‖y-z‖^2 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.sub_re,
    Complex.add_im,Complex.sub_im,Complex.mul_re,Complex.conj_im,Complex.conj_re]
  ring

theorem polar_test [NeZero q] (χ : DC q) (hX : 0 < X) (Φ : 𝓢(ℝ, ℂ)) (s t : Finset ℕ) :
    2 * (test s sharp Φ X χ * conj (test t sharp Φ X χ)).re =
      ‖test (s ∪ t) sharp Φ X χ‖^2 + ‖test (s ∩ t) sharp Φ X χ‖^2 -
      ‖test (s \ t) sharp Φ X χ‖^2 - ‖test (t \ s) sharp Φ X χ‖^2 := by
  let f (d : ℕ) := sharp d * ramTwist Φ X d χ
  have hu := eq_sub_of_add_eq (sum_union_inter (s₁ := s) (s₂ := t) (f := f))
  have hs := eq_sub_of_add_eq (split_sum f s t)
  have ht := eq_sub_of_add_eq (split_sum f t s)
  rw [inter_comm t s] at ht
  simp only [test_eq _ _ _ hX,f] at hu hs ht ⊢
  rw [hu,hs,ht]
  exact polar_sq ..

theorem cross_eq [NeZero q] (hX : 0 < X) (s t : Finset ℕ) :
    2 * cross q σ Φ X s t = quadratic q σ Φ X (s ∪ t) + quadratic q σ Φ X (s ∩ t)
      - quadratic q σ Φ X (s \ t) - quadratic q σ Φ X (t \ s) := by
  simp only [cross,quadratic,mean,← mul_div_assoc,mul_sum,polar_test _ hX,
    sum_sub_distrib,sum_add_distrib,sub_div,add_div]

theorem polar_mass (s t : Finset ℕ) :
    2 * bandMass (s ∩ t) = bandMass (s ∪ t) + bandMass (s ∩ t)
        - bandMass (s \ t) - bandMass (t \ s) := by
  let f (d : ℕ) := 1 / (d.totient : ℝ)
  have ht := split_sum f t s
  rw [inter_comm t s] at ht
  change 2 * (∑ d ∈ s ∩ t, f d) = ∑ d ∈ s ∪ t, f d + ∑ d ∈ s ∩ t, f d -
    ∑ d ∈ s \ t, f d - ∑ d ∈ t \ s, f d
  rw [sum_union_inter]
  linarith only [ht,split_sum f s t]

/-- Every part of the polarization obeys the slice bound, including the union. -/
theorem subset_control (hs : ∀ l ∈ s, Squarefree l)
    (hl : ∀ l ∈ s, Y * D ≤ (l:ℝ) ∧ (l:ℝ) ≤ P) (ha : a ∈ locals q) (hb : b ∈ locals q)
    (hu : t ⊆ slice s q a ∪ slice s q b) :
    Slice t q P ∧ (∀ d ∈ t, Squarefree d) ∧
    ∀ d ∈ t, Y * D ≤ ((a+b : ℕ):ℝ) * (d:ℝ) := by
  have he {d : ℕ} (c : ℕ) (hc : c ∈ locals q) (hd : d ∈ slice s q c) (hca : c ≤ a+b) :
      0 < d ∧ (d:ℝ) ≤ P ∧ d.Coprime q ∧ Squarefree d ∧
      Y * D ≤ ((a+b : ℕ):ℝ) * (d:ℝ) := by
    obtain ⟨hc',hv⟩ := slice_properties hc hs hl
    have hsf := (Nat.squarefree_mul_iff.mp (hs _ ((mem_slice (pos hc)).mp hd).2)).2.2
    exact ⟨hc'.pos _ hd,hc'.le _ hd,hc'.unit _ hd,hsf,
      (hv _ hd).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hca) (by positivity))⟩
  have hf (d : ℕ) (hd : d ∈ t) : 0 < d ∧ (d:ℝ) ≤ P ∧ d.Coprime q ∧ Squarefree d ∧
      Y * D ≤ ((a+b : ℕ):ℝ) * (d:ℝ) := by
    rcases mem_union.mp (hu hd) with h | h
    · exact he a ha h (by omega)
    · exact he b hb h (by omega)
  exact ⟨⟨fun _ h => (hf _ h).1,fun _ h => (hf _ h).2.1,fun _ h => (hf _ h).2.2.1⟩,
    fun _ h => (hf _ h).2.2.2.1,fun _ h => (hf _ h).2.2.2.2⟩

theorem crossing_error [NeZero q] (hX : 0 < X) (h : Accurate q σ Φ X P D R)
    (hs : ∀ l ∈ s, Squarefree l) (hl : ∀ l ∈ s, X / q * D ≤ (l:ℝ) ∧ (l:ℝ) ≤ P)
    (ha : a ∈ locals q) (hb : b ∈ locals q) :
    |cross q σ Φ X (slice s q a) (slice s q b) - dens q * energy Φ * joints s q a b| ≤
      2 * R * ((a:ℝ)+b) := by
  let A := slice s q a
  let B := slice s q b
  have ha₀ := pos ha
  have he (t : Finset ℕ) (ht : t ⊆ A ∪ B) :
      |quadratic q σ Φ X t - dens q * energy Φ * bandMass t| ≤ ((a:ℝ)+b) * R := by
    obtain ⟨hs',hf,hb'⟩ := subset_control hs hl ha hb ht
    simpa only [Nat.cast_add] using h t hs' hf (a+b) (by omega) hb'
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he (A ∪ B) (Subset.refl _))
  obtain ⟨h₃,h₄⟩ := abs_le.mp (he (A ∩ B) (inter_subset_left.trans subset_union_left))
  obtain ⟨h₅,h₆⟩ := abs_le.mp (he (A \ B) (sdiff_subset.trans subset_union_left))
  obtain ⟨h₇,h₈⟩ := abs_le.mp (he (B \ A) (sdiff_subset.trans subset_union_right))
  have hm := congrArg (fun z => dens q * energy Φ * z) (polar_mass A B)
  have hp := cross_eq (q := q) (σ := σ) (Φ := Φ) hX A B
  change |cross q σ Φ X A B - dens q * energy Φ * bandMass (A ∩ B)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [hm,hp,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

end BandOverlap

end
end PrimeVariance
