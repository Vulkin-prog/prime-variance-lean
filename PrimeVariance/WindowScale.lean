module

public import PrimeVariance.WindowCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scale and coefficient control for products of at most ten factors -/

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
variable {d q r e a n m j k p i l o J b₁ b₂ l₁ l₂ r₁ r₂ : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {Λ₀ : ℕ → ℝ}
variable {W Φ : 𝓢(ℝ, ℂ)} {φ ψ : ℝ → ℂ}
variable {A₀ B₀ C₀ D₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ} {v₁ τ ρ ν ℓ₀ α : ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {t₀ i₀ j₀ : ℤ}

open Vaughan
open Sift (Factor degree volume product bundle product_cons volume_cons degree_cons volume_one bundle_valid)

variable {p₁ p₂ p₃ p₄ : Factor} {G₁ G₂ G₃ G₄ L₀ L₁ L₂ : List Factor}


structure WindowRange (H T : ℝ) : Prop where
  one : 1 ≤ H
  room : 2^30 * H^5 ≤ T

namespace WindowRange
variable (h : WindowRange H T)
include h

theorem pos : 0 < H := zero_lt_one.trans_le h.one

theorem within : H^5 ≤ T :=
  (le_mul_of_one_le_left (by have := h.pos; positivity) (by norm_num : (1:ℝ) ≤ 2^30)).trans h.room

theorem oneT : 1 ≤ T := (one_le_pow₀ h.one).trans h.within

theorem expand (hd : j ≤ 30) (hm : M ≤ H^5) : 2^j*M ≤ T := by
  have := h.pos
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2:ℝ)^j)).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd)
      (by positivity)).trans h.room)

end WindowRange

def SmoothPiece (p : Factor) (K : ℝ) : Prop :=
  ∃ (φ : ℝ → ℂ) (N : ℝ) (u : ℂ), Narrow φ ∧ Profile φ K ∧ 1 ≤ N ∧ N ≤ 2*p.scale ∧
    ‖u‖ ≤ K ∧ ∀ i, lift p.fn i = u * evaluation φ N i

structure WindowPiece (p : Factor) (H T K : ℝ) : Prop where
  valid : p.Valid T K
  small : p.degree ≤ 2
  large : H < p.scale → SmoothPiece p K

structure ProductBox (G : List Factor) (H T K : ℝ) : Prop where
  good : ∀ p ∈ G, WindowPiece p H T K
  degree_le : degree G ≤ 30
  vol : volume G ≤ H^5

namespace ProductBox
variable (h : ProductBox G₁ H T K)
include h

theorem valid (p) (hp : p ∈ G₁) : p.Valid T K := (h.good p hp).valid

theorem one : 1 ≤ volume G₁ := volume_one h.valid

theorem pos : 0 < volume G₁ := zero_lt_one.trans_le h.one

theorem perm (hp : G₁.Perm G₂) : ProductBox G₂ H T K :=
  ⟨fun p hm => h.good p (hp.mem_iff.mpr hm),
    (degree_perm hp).symm.le.trans h.degree_le,(volume_perm hp).symm.le.trans h.vol⟩

theorem bundle_ok (hx : WindowRange H T) (hk : Budget (T^16) K) :
    (bundle G₁).Valid T K := bundle_valid hx.oneT hk.control h.valid

theorem limit (hx : WindowRange H T) : 2^degree G₁ * volume G₁ ≤ T :=
  hx.expand h.degree_le h.vol

omit h in
theorem left (h : ProductBox (G₁++G₂) H T K) : ProductBox G₁ H T K := by
  have h₁ := volume_one (G:=G₁) (T:=T) (K:=K) (fun _ hm => h.valid _ (List.mem_append_left _ hm))
  have h₂ := volume_one (G:=G₂) (T:=T) (K:=K) (fun _ hm => h.valid _ (List.mem_append_right _ hm))
  refine ⟨fun _ hm => h.good _ (List.mem_append_left _ hm),?_,?_⟩
  · have := h.degree_le
    rw [degree_append] at this
    omega
  · exact (le_mul_of_one_le_right (zero_le_one.trans h₁) h₂).trans
      ((volume_append G₁ G₂).symm.le.trans h.vol)

omit h in
theorem right (h : ProductBox (G₁++G₂) H T K) : ProductBox G₂ H T K :=
  (h.perm List.perm_append_comm).left

omit h in
theorem head (h : ProductBox (p₁::G₁) H T K) : ProductBox [p₁] H T K :=
  left (G₂:=G₁) h

omit h in
theorem tail (h : ProductBox (p₁::G₁) H T K) : ProductBox G₁ H T K :=
  right (G₁:=[p₁]) h

omit h in
theorem multiply (h : ProductBox (G₁++G₂) H T K) (hx : WindowRange H T)
    (hk : Budget (T^16) K) (hω : ∀ i j, f (i*j) = f i * f j) :
    complete T (product (G₁++G₂)) f = complete T (product G₁) f * complete T (product G₂) f := by
  rw [product_append]
  apply complete_mul (zero_le_one.trans hx.oneT)
    (h.left.bundle_ok hx hk).above (h.right.bundle_ok hx hk).above _ hω
  have hh := h.limit hx
  rw [degree_append,volume_append,pow_add] at hh
  exact le_trans (le_of_eq (by simp only [bundle]; ring)) hh

omit h in
theorem cons (h : ProductBox (p₁::G₁) H T K) (hx : WindowRange H T)
    (hk : Budget (T^16) K) (hω : ∀ i j, f (i*j) = f i * f j) :
    complete T (product (p₁::G₁)) f = complete T p₁.fn f * complete T (product G₁) f := by
  simpa only [List.singleton_append,show Sift.product [p₁] = p₁.fn by simp [Sift.product]] using
    multiply (G₁:=[p₁]) (G₂:=G₁) h hx hk hω

end ProductBox

end Height


end
end PrimeVariance
