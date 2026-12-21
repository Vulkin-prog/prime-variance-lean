module

public import PrimeVariance.CellGrid
public import PrimeVariance.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Hybrid localization by integer parts of logarithms -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Height

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι κ : Type*} {F : Finset ι} {G : Finset κ} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G₀ V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o J h b₁ b₂ l₁ l₂ r₁ r₂ : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {Λ₀ : ℕ → ℝ}
variable {W Φ : 𝓢(ℝ, ℂ)} {φ ψ : ℝ → ℂ}
variable {A₀ B₀ C₀ D₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ} {v₁ τ ρ ν ℓ₀ α : ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {t₀ i₀ j₀ : ℤ}

structure LocalSieve (F : Finset ι) (ω : ι → ℕ → ℂ) (D : ℝ) : Prop where
  one : 1 ≤ D
  mul : ∀ u i j, ω u (i * j) = ω u i * ω u j
  bound : ∀ {s : Finset ℕ} {N : ℝ} {a : ℕ}, 1 ≤ N →
    (∀ i ∈ s, a ≤ i ∧ (i:ℝ) ≤ a + N) →
    SieveBound F s ω (28*N+16*D)

open LargeSieve

theorem local_fixed [Fintype ι] (s : ι → ℕ) [∀ i, NeZero (s i)]
    (hs : Function.Injective s) (hS : 1 ≤ S) (hsS : ∀ i, (s i : ℝ) ≤ 2*S)
    (a : ℕ) [NeZero a] (F : Finset (Characters (fun i => s i * a))) :
    LocalSieve F (values (fun i => s i * a)) (S^2*a) where
  one := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS) (by exact_mod_cast NeZero.pos a)
  mul := by
    intro u i j
    simp only [values,Nat.cast_mul,map_mul]
  bound := by
    intro t N b hN ht z
    let u := t.image (Nat.cast : ℕ → ℤ)
    have hu : ∀ m ∈ u, (b:ℤ) ≤ m ∧ (m:ℝ) ≤ ((b:ℤ):ℝ)+N := by
      intro m hm
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      simpa only [Int.cast_natCast,Nat.cast_le] using ht n hn
    have h := (lemma_4_1 s hs (zero_le_one.trans hS) hsS (dvd_refl a)
      F hN u b hu).1 (fun m => z m.toNat)
    have h' : Set.InjOn (Nat.cast : ℕ → ℤ) t := Nat.cast_injective.injOn
    simp only [u,sum_image h',Int.toNat_natCast,LargeSieve.kernel,Int.cast_natCast] at h
    rw [mul_assoc (16:ℝ) (S^2)] at h
    exact h

theorem local_single (q : ℕ) [NeZero q] :
    LocalSieve (primitive q) (fun χ i => χ i) q := by
  have ht := local_fixed (fun _ : Unit => 1) (fun _ _ _ => Subsingleton.elim _ _)
    (le_refl 1) (fun _ => by norm_num) q univ
  simp only [one_mul,one_pow] at ht
  refine ⟨by exact_mod_cast NeZero.pos q,fun u i j => by simp,?_⟩
  intro s N a hn ha z
  have h := ht.bound hn ha z
  rw [Fintype.sum_sigma] at h
  simp only [Fintype.sum_unique,values] at h
  rw [← sum_coe_sort (primitive q)]
  let L := fun m : ℕ => ∑ y : ↥(primitive m), ‖∑ j ∈ s, z j * y.val j‖^2
  change L (1*q) ≤ _ at h
  rw [one_mul] at h
  exact h

def point (x : ℝ) (i : ℕ) := (Real.log i-x)/128

theorem close_logs (hn : 0 < n) (ha : 0 < a) (hi : 0 < i)
    (ha' : 0 ≤ point x a) (he : binNumber n (point x) a = binNumber n (point x) i)
    (hi' : (i:ℝ) ≤ M) : (i:ℝ) ≤ a + 128*M/n := by
  have ht := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) ha')
  have hu := Nat.lt_floor_add_one (n*point x i)
  unfold binNumber at he
  rw [he] at ht
  have hl : Real.log i - Real.log a ≤ 128/(n:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    unfold point at ht hu
    linarith
  have hb := Real.log_le_sub_one_of_pos (show 0 < (a:ℝ)/i by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hb
  have h₀ : (1:ℝ)-a/(i:ℝ) ≤ 128/n := by linarith
  have h₁ := mul_le_mul h₀ hi' (Nat.cast_nonneg _) (by positivity)
  rw [sub_mul,one_mul,div_mul_cancel₀ _ (by positivity),div_mul_eq_mul_div] at h₁
  linarith

theorem cell_support (hn : 0 < n) (hs : Within s M)
    (hx : ∀ i ∈ s, 0 ≤ point x i) (j : ℕ) :
    ∃ a : ℕ, ∀ i ∈ bucket s (binNumber n (point x)) j,
      a ≤ i ∧ (i:ℝ) ≤ a + (1+128*M/n) := by
  let G := bucket s (binNumber n (point x)) j
  rcases G.eq_empty_or_nonempty with h|h
  · exact ⟨0,fun _ hi => (notMem_empty _ (h ▸ (show _ ∈ G from hi))).elim⟩
  let a := G.min' h
  have ha : a ∈ G := min'_mem G h
  have ha' := (mem_filter.mp ha).1
  refine ⟨a,fun i hi => ⟨min'_le _ _ hi,?_⟩⟩
  obtain ⟨hi',he⟩ := mem_filter.mp hi
  obtain ⟨hi₀,hM⟩ := hs i hi'
  have hu := close_logs hn (hs _ ha').1 hi₀ (hx _ ha')
    ((mem_filter.mp ha).2.trans he.symm) hM
  linarith

end Height


end
end PrimeVariance
