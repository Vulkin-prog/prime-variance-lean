module

public import PrimeVariance.WindowProducts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact grouping at the fifth-root scale -/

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


/-- Partition the factors without taking logarithms of their lengths. -/
inductive Grouping (G : List Factor) (H : ℝ) : Prop
  | balanced {U V : List Factor} (hp : G.Perm (U++V)) (hu : volume U ≤ H^3) (hv : volume V ≤ H^3)
  | smooth {p : Factor} {U : List Factor} (hp : G.Perm (p::U)) (hl : H < p.scale) (hu : volume U ≤ H^3)
  | triple {p q r : Factor} {U : List Factor} (hp : G.Perm (p::q::r::U))
      (ha : H < p.scale) (hb : H < q.scale) (hc : H < r.scale) (hu : volume U ^ 2 ≤ H)

theorem from_two (hh : 1 ≤ H) (hvol : volume G₁ ≤ H^5) (hp : G₁.Perm (G₂++G₃))
    (h₂ : H^2 ≤ volume G₂) : volume G₃ ≤ H^3 := by
  have hh' := zero_lt_one.trans_le hh
  rw [volume_perm hp,volume_append] at hvol
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (by positivity) h₂)
  exact hvol.trans (by
    rw [show (5:ℕ) = 2+3 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity))

theorem greedy_group (hh : 1 ≤ H) (hvol : volume G₁ ≤ H^5)
    (hp : G₁.Perm (G₂++(G₃++G₄))) (hl : volume G₂ ≤ H^3) (hr : volume G₄ ≤ H^3)
    (hs : ∀ p ∈ G₃, 1 ≤ p.scale ∧ p.scale ≤ H) :
    Grouping G₁ H := by
  have hh' := zero_lt_one.trans_le hh
  induction G₃ generalizing G₂ with
  | nil => exact .balanced hp hl hr
  | cons p G₃ ih =>
    rcases le_total (H^2) (volume G₂) with hu|hu
    · exact .balanced hp hl (from_two hh hvol hp hu)
    · have hp' : G₁.Perm ((G₂++[p])++(G₃++G₄)) := by simpa using hp
      obtain ⟨hlp,hup⟩ := hs p (by simp)
      refine ih hp' ?_ (fun _ hm => hs _ (.tail _ hm))
      have hp₀ := zero_lt_one.trans_le hlp
      rw [volume_append,show volume [p] = p.scale by simp [volume],pow_succ H 2]
      exact mul_le_mul hu hup hp₀.le (sq_nonneg _)

theorem single_group (hh : 1 ≤ H) (hvol : volume G₁ ≤ H^5)
    (hp : G₁.Perm (p₁::G₂)) (hl : H < p₁.scale) (hu : H^2 ≤ p₁.scale) :
    Grouping G₁ H :=
  .smooth hp hl (from_two (G₂:=[p₁]) hh hvol hp (by simpa [volume] using hu))

theorem pair_group (hh : 1 ≤ H) (hvol : volume G₁ ≤ H^5)
    (hp : G₁.Perm (p₁::p₂::G₂)) (h₁ : H < p₁.scale) (h₂ : H < p₂.scale)
    (hu : p₁.scale*p₂.scale ≤ H^3) : Grouping G₁ H := by
  have hv : volume [p₁,p₂] = p₁.scale*p₂.scale := by simp [volume]
  have hw : H^2 ≤ volume [p₁,p₂] := by
    rw [hv,sq]
    exact mul_le_mul h₁.le h₂.le (zero_le_one.trans hh) (by linarith)
  exact .balanced (U:=[p₁,p₂]) (V:=G₂) hp (hv.le.trans hu) (from_two hh hvol hp hw)

theorem small_complement (hh : 1 ≤ H)
    (hn' : 0 ≤ M) (h : x*(y*(z*M)) ≤ H^5) (hx : H < x) (hy : H < y) (hz : H < z)
    (hm : H^3 ≤ x*y) (hn : H^3 ≤ y*z) (hp : H^3 ≤ x*z) : M^2 ≤ H := by
  have hh' := zero_lt_one.trans_le hh
  have hx' := hh'.trans hx
  have hy' := hh'.trans hy
  have hz' := hh'.trans hz
  have he : H^9 ≤ (x*y*z)^2 := by
    calc
      _ = H^3 * H^3 * H^3 := by ring
      _ ≤ (x*y)*(y*z)*(x*z) := by gcongr
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show 0 < H^9 by positivity)
  calc
    _ ≤ (x*y*z)^2*M^2 := mul_le_mul_of_nonneg_right he (sq_nonneg M)
    _ = (x*(y*(z*M)))^2 := by ring
    _ ≤ (H^5)^2 := pow_le_pow_left₀ (by positivity) h _
    _ = _ := by ring



theorem group_three (hh : 1 ≤ H) (hvol : volume G₁ ≤ H^5)
    (hp : G₁.Perm (p₁::p₂::p₃::G₂)) (h₁ : H < p₁.scale) (h₂ : H < p₂.scale)
    (h₃ : H < p₃.scale) (hu : 0 ≤ volume G₂) : Grouping G₁ H := by
  rcases le_total (p₁.scale*p₂.scale) (H^3) with ha|ha
  · exact pair_group hh hvol hp h₁ h₂ ha
  rcases le_total (p₁.scale*p₃.scale) (H^3) with hb|hb
  · exact pair_group hh hvol (hp.trans (.cons _ (.swap _ _ _))) h₁ h₃ hb
  rcases le_total (p₂.scale*p₃.scale) (H^3) with hc|hc
  · exact pair_group hh hvol
      (hp.trans ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)))) h₂ h₃ hc
  rw [volume_perm hp,volume_cons,volume_cons,volume_cons] at hvol
  exact .triple hp h₁ h₂ h₃ (small_complement hh hu hvol h₁ h₂ h₃ ha hc hb)

theorem by_large (hh : 1 ≤ H) (hvol : volume G₁ ≤ H^5)
    (hgood : ∀ p ∈ G₁, p.Valid T K)
    (hp : G₁.Perm (G₂++G₃)) (hbig : ∀ p ∈ G₂, H < p.scale)
    (hs : ∀ p ∈ G₃, 1 ≤ p.scale ∧ p.scale ≤ H) : Grouping G₁ H := by
  have he : volume [] ≤ H^3 := by simpa [volume] using (one_le_pow₀ hh (n:=3))
  have hl : H^2 ≤ H^3 := pow_le_pow_right₀ hh (by decide)
  match G₂ with
  | [] => exact greedy_group (G₂:=[]) (G₄:=[]) hh hvol (by simpa using hp) he he hs
  | [p] =>
    rcases le_total (H^2) p.scale with h|h
    · exact single_group hh hvol hp (hbig _ (by simp)) h
    · exact greedy_group (G₂:=[p]) (G₄:=[]) hh hvol (by simpa using hp)
        (by simpa [volume] using h.trans hl) he hs
  | [p,q] =>
    rcases le_total (H^2) p.scale with h|h
    · exact single_group hh hvol hp (hbig _ (by simp)) h
    rcases le_total (H^2) q.scale with h'|h'
    · exact single_group hh hvol (hp.trans (.swap _ _ _)) (hbig _ (by simp)) h'
    have hp' : G₁.Perm ([p]++(G₃++[q])) :=
      hp.trans (.cons p (List.perm_append_comm (l₁:=[q]) (l₂:=G₃)))
    exact greedy_group hh hvol hp' (by simpa [volume] using h.trans hl)
      (by simpa [volume] using h'.trans hl) hs
  | p::q::r::G =>
    refine group_three hh hvol hp (hbig _ (by simp)) (hbig _ (by simp)) (hbig _ (by simp))
      (zero_le_one.trans (volume_one (T:=T) (K:=K) ?_))
    intro t ht
    exact hgood t (hp.mem_iff.mpr (.tail _ (.tail _ (.tail _ ht))))

theorem grouping (hh : 1 ≤ H) (hvol : volume G₁ ≤ H^5) (hgood : ∀ p ∈ G₁, p.Valid T K) :
    Grouping G₁ H := by
  refine by_large hh hvol hgood
    (List.filter_append_perm (fun p => decide (H < p.scale)) G₁).symm ?_ ?_
  · intro p hp
    exact of_decide_eq_true (List.mem_filter.mp hp).2
  · intro p hp
    obtain ⟨hl,hu⟩ := List.mem_filter.mp hp
    exact ⟨(hgood _ hl).one, by simpa using hu⟩

end Height

end
end PrimeVariance
