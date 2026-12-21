module

public import PrimeVariance.Regroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fitting a reduced list into the three second moments -/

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

theorem Ordered.tail (h : Ordered (p₁::G)) : Ordered G := (List.pairwise_cons.mp h).2
theorem Ordered.le (h : Ordered (p₁::G)) (hm : p₂ ∈ G) : p₁.scale ≤ p₂.scale :=
  (List.pairwise_cons.mp h).1 p₂ hm

theorem at_most_three (hv : 1 ≤ V) (h : Reduced [p₁,p₂,p₃] T K V) (W : ℝ) :
    affordable (product [p₁,p₂,p₃]) T V W K := by
  have hd := h.short
  simp only [degree_cons] at hd
  refine ⟨p₁,p₂,p₃,h.good _ (by simp),h.good _ (by simp),h.good _ (by simp),
    by omega,by omega,by omega,?_,?_,?_⟩
  · simpa [volume,mul_assoc] using h.size
  · exact fits_three hv (h.small _ (by simp)) (h.small _ (by simp)) (h.small _ (by simp))
      (h.good _ (by simp)).one _ _
  · simp [product]

theorem Reduced.pad (h : Reduced G T K V) (hv : 1 ≤ V)
    (hd : degree G < 12) : Reduced (Factor.unit::G) T K V := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact Factor.unit_valid _ _
    · exact h.good _ hp
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact hv
    · exact h.small _ hp
  · simp only [degree_cons,Factor.unit]; omega
  · simpa [Factor.unit] using h.size

theorem cases_short (hv : 1 ≤ V) (h : Reduced G T K V)
    (hl : G.length ≤ 2) (W : ℝ) : affordable (product G) T V W K := by
  have hh : ∀ p r : Factor, Reduced [p,r] T K V →
      affordable (product [p,r]) T V W K := by
    intro p r h
    have hd := h.short
    simp only [degree_cons] at hd
    refine ⟨p,r,Factor.unit,h.good _ (by simp),h.good _ (by simp),
      Factor.unit_valid _ _,by omega,by omega,by decide,?_,?_,?_⟩
    · simpa [volume,Factor.unit] using h.size
    · exact fits_three hv (h.small _ (by simp)) (h.small _ (by simp)) hv le_rfl _ _
    · simp [product,Factor.unit]
  rcases G with _|⟨p,_|⟨r,_|⟨l,G⟩⟩⟩
  · have h' := (h.pad hv (by simp [degree])).pad hv (by simp [degree,Factor.unit])
    simpa [product,Factor.unit] using hh _ _ h'
  · have hd := h.short
    simp only [degree_cons] at hd
    refine ⟨p,Factor.unit,Factor.unit,h.good _ (by simp),Factor.unit_valid _ _,
      Factor.unit_valid _ _,by omega,by decide,by decide,?_,?_,?_⟩
    · simpa [volume,Factor.unit] using h.size
    · exact fits_three hv (h.small _ (by simp)) hv hv le_rfl _ _
    · simp [product,Factor.unit]
  · exact hh _ _ h
  · simp at hl

theorem case_four (hc : Capacity T V W₀) (hk : Bounds (T^16) K)
    (h : Reduced [p₁,p₂,p₃,p₄] T K V) (ho : Ordered [p₁,p₂,p₃,p₄]) :
    affordable (product [p₁,p₂,p₃,p₄]) T V W₀ K := by
  have h₁ := h.good p₁ (by simp)
  have h₂ := h.good p₂ (by simp)
  have h₃ := h.good p₃ (by simp)
  have h₄ := h.good p₄ (by simp)
  have h₁₂ := h₁.join h₂ hc.height hk
  have hd := h.short
  simp only [degree_cons] at hd
  have hp : p₄.scale*p₃.scale*(p₁.scale*p₂.scale) ≤ T := by
    simpa [volume,mul_comm,mul_left_comm,mul_assoc] using h.size
  refine ⟨p₄,p₃,p₁.join p₂,h₄,h₃,h₁₂,by omega,by omega,
    by simp only [Factor.join]; omega,hp,?_,?_⟩
  · refine hc.four_groups h₄.one h₃.one h₁₂.one (ho.tail.tail.le (by simp))
      (h.small _ (by simp)) ?_ hp
    exact mul_le_mul (ho.le (by simp)) (ho.tail.le (by simp)) (zero_le_one.trans h₂.one)
      (zero_le_one.trans h₄.one)
  · simp [product,Factor.join,mul_comm,mul_left_comm]

theorem case_five (hc : Capacity T V W₀) (hk : Bounds (T^16) K)
    (h : Reduced [p₁,p₂,p₃,p₄,p₅] T K V) (ho : Ordered [p₁,p₂,p₃,p₄,p₅])
    (hu : V < p₁.scale*p₂.scale) :
    affordable (product [p₁,p₂,p₃,p₄,p₅]) T V W₀ K := by
  have h₁ := h.good p₁ (by simp)
  have h₂ := h.good p₂ (by simp)
  have h₃ := h.good p₃ (by simp)
  have h₄ := h.good p₄ (by simp)
  have h₅ := h.good p₅ (by simp)
  have h₁₂ := h₁.join h₂ hc.height hk
  have h₃₄ := h₃.join h₄ hc.height hk
  have hd := h.short
  simp only [degree_cons] at hd
  have hp : p₁.scale*p₂.scale*(p₃.scale*p₄.scale)*p₅.scale ≤ T := by
    simpa [volume,mul_assoc] using h.size
  refine ⟨p₁.join p₂,p₃.join p₄,p₅,h₁₂,h₃₄,h₅,
    by simp only [Factor.join]; omega,by simp only [Factor.join]; omega,by omega,hp,?_,?_⟩
  · have h' : V ≤ p₃.scale*p₄.scale := hu.le.trans (mul_le_mul (ho.le (by simp))
      (ho.tail.le (by simp)) (zero_le_one.trans h₂.one) (zero_le_one.trans h₃.one))
    refine hc.five_groups hu.le h' h₅.one ?_ hp
    have hp₀ := zero_le_one.trans h₅.one
    rw [show (4:ℕ) = 2+2 by decide,pow_add,sq]
    exact mul_le_mul (mul_le_mul (ho.le (by simp)) (ho.tail.le (by simp))
      (zero_le_one.trans h₂.one) hp₀) (mul_le_mul (ho.tail.tail.le (by simp))
      (ho.tail.tail.tail.le (by simp)) (zero_le_one.trans h₄.one) hp₀)
      (zero_le_one.trans h₃₄.one) (mul_self_nonneg _)
  · simp [product,Factor.join,mul_assoc]


theorem case_six (hc : Capacity T V W₀)
    (h : Reduced (p₁::p₂::p₃::p₄::p₅::p₆::G) T K V)
    (ho : Ordered (p₁::p₂::p₃::p₄::p₅::p₆::G)) (hu : V < p₁.scale*p₂.scale) : False := by
  have ha := zero_le_one.trans (h.good p₂ (by simp)).one
  have hb := zero_le_one.trans (h.good p₃ (by simp)).one
  have hd := zero_le_one.trans (h.good p₅ (by simp)).one
  have h₂ : V < p₃.scale*p₄.scale := hu.trans_le
    (mul_le_mul (ho.le (by simp)) (ho.tail.le (by simp)) ha hb)
  have h₃ : V < p₅.scale*p₆.scale := hu.trans_le
    (mul_le_mul (ho.le (by simp)) (ho.tail.le (by simp)) ha hd)
  have hv := zero_lt_one.trans_le hc.pos
  have hi := hv.trans hu
  have hj := hv.trans h₂
  have hl := hv.trans h₃
  have hg : 1 ≤ volume G := volume_one (T := T) (K := K) fun p hp => h.good p (by simp [hp])
  refine hc.six_groups hu h₂ h₃ ?_
  refine (le_mul_of_one_le_right (by positivity) hg).trans ?_
  simpa only [volume_cons,mul_assoc] using h.size

theorem regroup (hc : Capacity T V W₀) (hk : Bounds (T^16) K)
    (h : Reduced G T K V) : affordable (product G) T V W₀ K := by
  suffices hh : ∀ n : ℕ, ∀ G : List Factor, G.length ≤ n → Reduced G T K V →
      affordable (product G) T V W₀ K from hh _ _ le_rfl h
  intro n
  induction n with
  | zero =>
    exact fun _ hl h => cases_short hc.pos h (by omega) _
  | succ n ih =>
    intro H hlen hH
    obtain ⟨L,hp,ho⟩ := ordered_perm H
    have hh := hH.perm hp
    have hl := hp.length_eq.le.trans hlen
    rw [show product H = product L from (hp.map Factor.fn).prod_eq.symm]
    rcases L with _|⟨a,_|⟨b,_|⟨c,G'⟩⟩⟩
    · exact cases_short hc.pos hh (by simp) _
    · exact cases_short hc.pos hh (by simp) _
    · exact cases_short hc.pos hh (by simp) _
    by_cases hm : a.scale*b.scale ≤ V
    · have he : product (a::b::c::G') = product ((a.join b)::c::G') := by
        simp only [product_cons,Factor.join,mul_assoc]
      rw [he]
      exact ih _ (by simp only [List.length_cons] at hl ⊢; omega) (hh.merge hc.height hk hm)
    have hu := lt_of_not_ge hm
    rcases G' with _|⟨d,_|⟨e,_|⟨f,G'⟩⟩⟩
    · exact at_most_three hc.pos hh _
    · exact case_four hc hk hh ho
    · exact case_five hc hk hh ho hu
    · exact (case_six hc hh ho hu).elim

theorem Frame.reduced_box (fr : Frame F ω T V E K W₀) (hj₀ : 0 < j) (hj : (j:ℝ) ≤ T)
    (h : Reduced G T K V) :
    FourthDual F (twistAt (product G) j ω) (budget T W₀ E K) :=
  fr.affordable_box hj₀ hj (regroup fr.size fr.control h)

end Sift

end
end PrimeVariance
