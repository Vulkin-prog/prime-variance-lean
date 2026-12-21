module

public import PrimeVariance.Factor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Combining factors and sorting by length -/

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

open Vaughan
variable {C₀ D₀ : ArithmeticFunction ℝ}

variable {p₁ p₂ p₃ p₄ p₅ p₆ : Factor} {G H₀ G₁ G₂ : List Factor}

def product (G : List Factor) := (G.map Factor.fn).prod
def volume (G : List Factor) := (G.map Factor.scale).prod
def degree (G : List Factor) := (G.map (fun p => p.degree+1)).sum
def bundle (G : List Factor) : Factor := ⟨product G,volume G,degree G⟩

@[simp] theorem product_cons (p : Factor) (G : List Factor) :
    product (p::G) = p.fn * product G := by simp [product]
@[simp] theorem volume_cons (p : Factor) (G : List Factor) :
    volume (p::G) = p.scale * volume G := by simp [volume]
@[simp] theorem degree_cons (p : Factor) (G : List Factor) :
    degree (p::G) = p.degree+1+degree G := by simp [degree]

theorem bundle_valid (ht : 1 ≤ T) (hk : Bounds (T^16) K)
    (h : ∀ p ∈ G, p.Valid T K) : (bundle G).Valid T K := by
  induction G with
  | nil => exact Factor.unit_valid _ _
  | cons p G ih =>
    have he : bundle (p::G) = p.join (bundle G) := by
      simp only [bundle,Factor.join,product_cons,volume_cons,degree_cons]
      rw [add_right_comm p.degree 1]
    rw [he]
    exact (h p (by simp)).join (ih fun _ hp => h _ (.tail _ hp)) ht hk

theorem volume_one (h : ∀ p ∈ G, p.Valid T K) : 1 ≤ volume G := by
  refine List.one_le_prod ?_
  intro m hm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  exact (h p hp).one

structure Reduced (G : List Factor) (T K V : ℝ) : Prop where
  good : ∀ p ∈ G, p.Valid T K
  small : ∀ p ∈ G, p.scale ≤ V
  short : degree G ≤ 12
  size : volume G ≤ T

def Ordered (G : List Factor) := G.Pairwise (fun p r => p.scale ≤ r.scale)

theorem ordered_perm (G : List Factor) :
    ∃ G' : List Factor, G'.Perm G ∧ Ordered G' := by
  let le (p r : Factor) := decide (p.scale ≤ r.scale)
  have ht (a b c : Factor) : le a b = true → le b c = true → le a c = true := by
    simpa only [le,decide_eq_true_eq] using
      (le_trans : a.scale ≤ b.scale → b.scale ≤ c.scale → a.scale ≤ c.scale)
  have hu (a b : Factor) : (le a b || le b a) = true := by
    simpa [le] using le_total a.scale b.scale
  exact ⟨_,List.mergeSort_perm G le,by
    simpa only [le,Ordered,decide_eq_true_eq] using List.pairwise_mergeSort ht hu G⟩

theorem Reduced.perm (h : Reduced G T K V) (hp : G₁.Perm G) : Reduced G₁ T K V := by
  refine ⟨fun p hm => h.good p (hp.mem_iff.mp hm),fun p hm => h.small p (hp.mem_iff.mp hm),?_,?_⟩
  · exact (hp.map (fun p => p.degree+1)).sum_eq.le.trans h.short
  · exact (hp.map Factor.scale).prod_eq.le.trans h.size

theorem Reduced.merge (h : Reduced (p₁::p₂::G) T K V)
    (ht : 1 ≤ T) (hk : Bounds (T^16) K)
    (hp : p₁.scale*p₂.scale ≤ V) : Reduced ((p₁.join p₂)::G) T K V := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact (h.good p₁ (by simp)).join (h.good p₂ (by simp)) ht hk
    · exact h.good _ (.tail _ (.tail _ hm))
  · intro p hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact hp
    · exact h.small _ (.tail _ (.tail _ hm))
  · have := h.short
    simp only [degree_cons,Factor.join] at *
    omega
  · simpa only [volume_cons,Factor.join,mul_assoc] using h.size

theorem fits_three (hv : 1 ≤ V) (hm : M ≤ V) (hn : N ≤ V) (hl : L ≤ V)
    (hL : 1 ≤ L) (T W : ℝ) : Fits T V W M N L :=
  Or.inl ⟨hm,by rw [sq]; have := zero_lt_one.trans_le hL; have := zero_lt_one.trans_le hv; gcongr⟩

def affordable (A : ArithmeticFunction ℝ) (T V W K : ℝ) :=
  ∃ p r l : Factor, p.Valid T K ∧ r.Valid T K ∧ l.Valid T K ∧
    p.degree ≤ 12 ∧ r.degree ≤ 12 ∧ l.degree ≤ 12 ∧
    p.scale*r.scale*l.scale ≤ T ∧ Fits T V W p.scale r.scale l.scale ∧
    A = p.fn * (r.fn * l.fn)

theorem Frame.affordable_box (fr : Frame F ω T V E K W₀) (hj₀ : 0 < j) (hj : (j:ℝ) ≤ T)
    (h : affordable A₀ T V W₀ K) :
    FourthDual F (twistAt A₀ j ω) (budget T W₀ E K) := by
  obtain ⟨p,r,l,hp,hr,hl,dp,dr,dl,hs,hf,rfl⟩ := h
  have hp₁ := hp.one
  have hr₁ := hr.one
  have hl₁ := hl.one
  have hp₀ := zero_lt_one.trans_le hp₁
  have hr₀ := zero_lt_one.trans_le hr₁
  have hpr : p.scale*r.scale ≤ T :=
    (le_mul_of_one_le_right (by positivity) hl₁).trans hs
  have h₁ := (le_mul_of_one_le_right hp₀.le hr₁).trans hpr
  have h₂ := (le_mul_of_one_le_left hr₀.le hp₁).trans hpr
  have h₃ := (le_mul_of_one_le_left (zero_le_one.trans hl₁)
    (one_le_mul_of_one_le_of_one_le hp₁ hr₁)).trans hs
  exact fr.small_box hj₀ hj (hp.packed fr.control.one h₁ dp) (hr.packed fr.control.one h₂ dr)
    (hl.packed fr.control.one h₃ dl) hs hf

end Sift


end
end PrimeVariance
