module

public import PrimeVariance.PowerMeans
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourth moments on the dual side of a completed character sum -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Sift

open Mixed Exc
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}
variable {v₁ τ ρ ν ℓ₀ α : ℝ} {Λ₀ : ℕ → ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {κ : Type*} {G₀ : Finset κ}
variable {h b₁ b₂ l₁ l₂ r₁ r₂ : ℕ}

open Vaughan

variable [NeZero q]

theorem single_polynomial (q : ℕ) [NeZero q] :
    PolynomialSieve (primitive q) (fun χ n => χ (n:ℕ)) q where
  nonneg := by positivity
  mul := fun _ _ _ => by simp
  bound := by
    intro t N hN ht z
    let u := t.image (Nat.cast : ℕ → ℤ)
    have h' : Set.InjOn (Nat.cast : ℕ → ℤ) t := Nat.cast_injective.injOn
    have hu : Window u N := by
      refine ⟨hN,?_,0,?_⟩
      · rw [show u.card = t.card from card_image_of_injOn h']
        exact card_within ht (by linarith)
      · intro m hm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        simp only [Int.cast_zero, Int.cast_natCast, zero_add]
        exact ⟨by positivity, (ht _ hn).2⟩
    have he := hu.sieve q fun m => z m.toNat
    simp only [u,sum_image h',Int.toNat_natCast,Int.cast_natCast] at he
    exact he.trans (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) q])
      (sum_nonneg fun _ _ => sq_nonneg _))

omit [NeZero q] in
theorem frequency_size (hm : 0 ≤ M) (hc : 0 ≤ C) (hx : M*C ≤ D) (hk : 0 ≤ K)
    (ht : D ≤ N^2) (hy : C ≤ N) :
    (28*(2*M*(2*M))+16*D)*(K*(2*M*C^2*(2*M*C^2))) ≤ 512*K*D^3*N^2 := by
  have hd := (mul_nonneg hm hc).trans hx
  have h₁ := (pow_le_pow_left₀ (mul_nonneg hm hc) hx 4).trans
    (by rw [pow_succ]; exact mul_le_mul_of_nonneg_left ht (by positivity) : D^4 ≤ D^3*N^2)
  have h₂ := mul_le_mul (pow_le_pow_left₀ (mul_nonneg hm hc) hx 2)
    (pow_le_pow_left₀ hc hy 2) (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₁ hk,
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ K*D by positivity)]

theorem frequency_one (hb : Bounds X K) (hm : 1 ≤ M) (hx : 2*M ≤ X)
    (hs : InScale s M) (hf : Bounded f s C) (hc : 0 ≤ C) (hu : M*C ≤ q)
    (ht : (q:ℝ) ≤ N^2) (hy : C ≤ N) :
    ∑ χ ∈ primitive q, ‖∑ n ∈ s, f n * χ n‖^4 ≤ 512*K*q^3*N^2 := by
  have h₂ : 1 ≤ 2*M := by linarith
  have hd (k : ℕ) (hk : 0 < k) (hle : (k : ℝ) ≤ 2*M*(2*M)) :
      (k.divisors.card : ℝ) ≤ K := by
    apply hb.tau hk
    rw [sq]
    exact hle.trans (mul_self_le_mul_self (by linarith) hx)
  have he := (single_polynomial q).product h₂ h₂ hs.within hs.within f f hd
  have hf' := hf.mass.trans (mul_le_mul_of_nonneg_right (card_within hs.within
    (by linarith)) (sq_nonneg _))
  conv_lhs at he => simp only [← sq,norm_pow,← pow_mul,poly]
  refine he.trans (le_trans ?_ (frequency_size (by linarith) hc hu hb.pos.le ht hy))
  have hk := hb.pos
  have hm₀ : 0 < M := by linarith
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_self_le_mul_self (mass_nonneg _ _) hf') hk.le) (by positivity)

theorem frequency (hb : Bounds X K) (hk : 4 ≤ K) (hs : Within s q) (hq : 2*(q:ℝ) ≤ X)
    (ht : (q:ℝ) ≤ N^2) (hy : 0 ≤ N)
    (hf : ∀ n ∈ s, ‖f n‖ ≤ N ∧ (n:ℝ)*‖f n‖ ≤ q) :
    ∑ χ ∈ primitive q, ‖∑ n ∈ s, f n * χ⁻¹ n‖^4 ≤ 512*K^9*q^3*N^2 := by
  have hinv : Set.MapsTo (Inv.inv : DC q → DC q) ↑(primitive q) ↑(primitive q) := by
    intro χ hχ
    exact (mem_primitive _).mpr (DirichletCharacter.IsPrimitive.inv ((mem_primitive _).mp hχ))
  refine (sum_le_sum_of_injOn Inv.inv inv_injective.injOn (image_subset_iff.mpr hinv)
    (g := fun (χ : DC q) => ‖∑ n ∈ s, f n * χ n‖^4) (fun _ _ => le_rfl) (fun _ _ _ => by positivity)).trans ?_
  have hK := hb.pos
  have hu : Within s X := fun n hn => ⟨(hs n hn).1,(hs n hn).2.trans (by linarith)⟩
  have hp (χ : DC q) : ∑ n ∈ s, f n * χ n =
      ∑ i ∈ range (depth X), ∑ n ∈ dyad s i, f n * χ n :=
    (sum_fiberwise_of_maps_to (fun n hn => depth_index hu hn) _).symm
  simp_rw [hp]
  have hc : ((range (depth X)).card:ℝ) ≤ K^2 := by
    rw [card_range]
    linarith [depth_le hb.scale hk hb.log]
  have he : 512*K^9*q^3*N^2 = (K^2)^4*(512*K*q^3*N^2) := by ring
  rw [he]
  refine power_uniform (by positivity) hc ?_
  intro i _
  by_cases hn : (dyad s i).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp
    positivity
  let L : ℝ := 2^i
  have hr : InScale (dyad s i) L := dyad_range hs i
  have hl : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hl' : 0 < L := by linarith
  have hX : 2*L ≤ X := by linarith [hr.upper (dyad_within hs i) hn]
  refine frequency_one hb hl hX hr (C := min N (q/L)) ?_ (by positivity)
    ?_ ht (min_le_left _ _)
  · intro n hn
    obtain ⟨h₁,h₂⟩ := hf _ (mem_filter.mp hn).1
    refine le_min h₁ ((le_div_iff₀ hl').mpr ?_)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (hr _ hn).2.1 (norm_nonneg _)).trans h₂
  · rw [mul_comm]
    exact (le_div_iff₀ hl').mp (min_le_right _ _)

end Sift


end
end PrimeVariance
