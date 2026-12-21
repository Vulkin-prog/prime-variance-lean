module

public import PrimeVariance.LargeSieve
public import PrimeVariance.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Large sieve for products of two Dirichlet polynomials -/

open Finset
open scoped Classical
noncomputable section
namespace PrimeVariance
@[expose] public section

/-- Finite support on positive integers at most M. -/
def Within (s : Finset ℕ) (M : ℝ) : Prop := ∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ M

def mass (s : Finset ℕ) (z : ℕ → ℂ) : ℝ := ∑ m ∈ s, ‖z m‖ ^ 2

theorem mass_nonneg (s : Finset ℕ) (z : ℕ → ℂ) : 0 ≤ mass s z :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- A polynomial evaluated at any complex character of the positive integers. -/
def poly (s : Finset ℕ) (z ω : ℕ → ℂ) : ℂ := ∑ m ∈ s, z m * ω m

namespace Product
variable {s t : Finset ℕ} {M N : ℝ}

def index (p : ℕ × ℕ) := p.1 * p.2

def support (s t : Finset ℕ) : Finset ℕ := (s ×ˢ t).image index

def fiber (s t : Finset ℕ) (k : ℕ) := (s ×ˢ t).filter fun p => index p = k

def coeff (s t : Finset ℕ) (z w : ℕ → ℂ) (k : ℕ) :=
  ∑ p ∈ fiber s t k, z p.1 * w p.2

theorem within_mul (hs : Within s M) (ht : Within t N) : Within (support s t) (M * N) := by
  intro k hk
  obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp hk
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  obtain ⟨hi0,hi'⟩ := hs i hi
  obtain ⟨hj0,hj'⟩ := ht j hj
  change 0 < i * j ∧ ((i * j : ℕ) : ℝ) ≤ M * N
  rw [Nat.cast_mul]
  exact ⟨Nat.mul_pos hi0 hj0, mul_le_mul hi' hj' (by positivity)
    ((Nat.cast_nonneg _).trans hi')⟩

theorem fiber_card {k : ℕ} (hk : 0 < k) : (fiber s t k).card ≤ k.divisors.card := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩, hk.ne'⟩
  · rintro ⟨i,j⟩ h₁ ⟨i',j'⟩ h₂ he
    change i = i' at he
    subst i'
    have h : i * j = k := (mem_filter.mp h₁).2
    have h' : i * j' = k := (mem_filter.mp h₂).2
    have hi : 0 < i := Nat.pos_of_ne_zero (fun e => by rw [e, zero_mul] at h; omega)
    rw [Nat.eq_of_mul_eq_mul_left hi (h.trans h'.symm)]

theorem eval (s t : Finset ℕ) (z w ω : ℕ → ℂ)
    (hω : ∀ i j, ω (i * j) = ω i * ω j) :
    poly s z ω * poly t w ω = poly (support s t) (coeff s t z w) ω := by
  have hm : ∀ p ∈ s ×ˢ t, index p ∈ support s t := fun _ h => mem_image_of_mem _ h
  have h := sum_fiberwise_of_maps_to hm (fun p => z p.1 * w p.2 * ω (index p))
  unfold poly coeff fiber
  simp only [sum_mul]
  have he (k : ℕ) : (∑ p ∈ s ×ˢ t with index p = k, z p.1 * w p.2 * ω k) =
      ∑ p ∈ s ×ˢ t with index p = k, z p.1 * w p.2 * ω (index p) :=
    sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
  simp_rw [he]
  rw [h, sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by simp only [index, hω]; ring

theorem mass_coeff (hs : Within s M) (ht : Within t N) (z w : ℕ → ℂ) (D : ℝ)
    (hD : ∀ k : ℕ, 0 < k → (k : ℝ) ≤ M * N → (k.divisors.card : ℝ) ≤ D) :
    mass (support s t) (coeff s t z w) ≤ D * (mass s z * mass t w) := by
  let f (p : ℕ × ℕ) := ‖z p.1 * w p.2‖ ^ 2
  have hm : ∀ p ∈ s ×ˢ t, index p ∈ support s t := fun _ h => mem_image_of_mem _ h
  calc
    _ ≤ ∑ k ∈ support s t, D * ∑ p ∈ fiber s t k, f p := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hk0,hk'⟩ := within_mul hs ht k hk
      have hd : ((fiber s t k).card : ℝ) ≤ D :=
        le_trans (Nat.cast_le.mpr (fiber_card hk0)) (hD k hk0 hk')
      have hc := cauchy_sum (fiber s t k) (fun _ => 1) (fun p => z p.1 * w p.2)
      simp only [one_mul, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
      exact hc.trans (mul_le_mul_of_nonneg_right hd (sum_nonneg fun _ _ => sq_nonneg _))
    _ = _ := by
      rw [← mul_sum, show ∑ k ∈ support s t, ∑ p ∈ fiber s t k, f p =
        ∑ p ∈ s ×ˢ t, f p from sum_fiberwise_of_maps_to hm f, sum_product]
      simp only [mass, f, norm_mul, mul_pow, ← mul_sum, ← sum_mul]

end Product

/-- The arithmetic input needed for multiplying polynomials. -/
structure PolynomialSieve {κ : Type*} (F : Finset κ) (ω : κ → ℕ → ℂ) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  mul : ∀ u i j, ω u (i * j) = ω u i * ω u j
  bound : ∀ {s : Finset ℕ} {N : ℝ}, 1 ≤ N → Within s N →
    SieveBound F s ω (28 * N + 16 * D)

namespace PolynomialSieve
variable {κ : Type*} {F : Finset κ} {ω : κ → ℕ → ℂ} {D : ℝ}

theorem product (h : PolynomialSieve F ω D) {s t : Finset ℕ} {M N : ℝ} (hM : 1 ≤ M)
    (hN : 1 ≤ N) (hs : Within s M) (ht : Within t N) (z w : ℕ → ℂ)
    {B : ℝ} (hB : ∀ k : ℕ, 0 < k → (k : ℝ) ≤ M * N → (k.divisors.card : ℝ) ≤ B) :
    ∑ u ∈ F, ‖poly s z (ω u) * poly t w (ω u)‖ ^ 2 ≤
      (28 * (M * N) + 16 * D) * (B * (mass s z * mass t w)) := by
  have hmn := one_le_mul_of_one_le_of_one_le hM hN
  simp_rw [fun u => Product.eval s t z w (ω u) (h.mul u)]
  refine (h.bound hmn (Product.within_mul hs ht) _).trans ?_
  exact mul_le_mul_of_nonneg_left (Product.mass_coeff hs ht z w B hB)
    (by linarith [h.nonneg])

end PolynomialSieve

namespace LargeSieve

variable {ι : Type*} (q : ι → ℕ)

/-- Restrict the integer kernel to the natural numbers. -/
def values (u : Characters q) (m : ℕ) : ℂ := u.2.val m

end LargeSieve

theorem fixedFactor_sieve {ι : Type*} [Fintype ι] (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hs : Function.Injective s) {S : ℝ} (hS : 0 ≤ S) (hsS : ∀ i, (s i : ℝ) ≤ 2 * S)
    {a e : ℕ} [NeZero a] [NeZero e] (ha : a ∣ e)
    (F : Finset (LargeSieve.Characters (fun i => s i * a))) :
    PolynomialSieve F (LargeSieve.values (fun i => s i * a)) (S ^ 2 * e) where
  nonneg := by positivity
  mul := by
    intro u i j
    simp only [LargeSieve.values, Nat.cast_mul, map_mul]
  bound := by
    intro t N hN ht z
    let u := t.image (Nat.cast : ℕ → ℤ)
    have hu : ∀ m ∈ u, 0 ≤ m ∧ (m : ℝ) ≤ ((0 : ℤ) : ℝ) + N := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
      simp only [Int.cast_zero, Int.cast_natCast, zero_add]
      exact ⟨by positivity, (ht _ hn).2⟩
    have h := (lemma_4_1 s hs hS hsS ha F hN u 0 hu).1 (fun m => z m.toNat)
    have h' : Set.InjOn (Nat.cast : ℕ → ℤ) t := Nat.cast_injective.injOn
    simp only [u, sum_image h', Int.toNat_natCast, LargeSieve.kernel, Int.cast_natCast] at h
    rw [mul_assoc (16 : ℝ) (S ^ 2)] at h
    exact h

end
end PrimeVariance
