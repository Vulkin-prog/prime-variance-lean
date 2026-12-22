module

public import PrimeVariance.DirectExceptional
public import PrimeVariance.StripLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Regroup small factors while retaining the original lists -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.IntervalPair
@[expose] public section

open Mixed Vaughan Sift Height
open scoped Moebius SchwartzMap FourierTransform
variable {ι κ : Type*} {F : Finset ι} {G₀ : Finset κ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V W₀ E Δ z x y u v δ ε θ ν : ℝ}
variable {q a d e i j k l m n p r t₀ u₀ h₀ J : ℕ} {s I : Finset ℕ}
variable {f b : ℕ → ℂ} {F₀ : ℝ → ℂ} {Φ W : 𝓢(ℝ,ℂ)} {c σ : Sign}
variable {ω : ι → ℕ → ℂ} {w : ι → ℝ} {a₁ a₂ a₃ : ι → ℂ}
variable {G₁ G₂ G₃ : List Factor} {p₁ p₂ p₃ : Factor}
variable {A₀ B₀ C₀ : ArithmeticFunction ℝ}

variable {L₁ L₂ L₃ L₄ L₅ L₆ : List Factor} {L₀ : List (List Factor)}

/-- Orders are by the lower endpoints of the product supports. -/
def IncreasingBlocks (l : List (List Factor)) : Prop :=
  l.Pairwise (fun a b => volume a ≤ volume b)

theorem IncreasingBlocks.rest (h : IncreasingBlocks (L₁::L₀)) :
    IncreasingBlocks L₀ := (List.pairwise_cons.mp h).2

theorem IncreasingBlocks.bound (h : IncreasingBlocks (L₁::L₀)) (hm : L₂ ∈ L₀) :
    volume L₁ ≤ volume L₂ := (List.pairwise_cons.mp h).1 _ hm

theorem sort_blocks (l : List (List Factor)) :
    ∃ r : List (List Factor), r.Perm l ∧ IncreasingBlocks r := by
  let le (p r : List Factor) := decide (volume p ≤ volume r)
  have ht (a b c : List Factor) : le a b = true → le b c = true → le a c = true := by
    simpa only [le,decide_eq_true_eq] using
      (le_trans : volume a ≤ volume b → volume b ≤ volume c → volume a ≤ volume c)
  have hu (a b : List Factor) : (le a b || le b a) = true := by
    simpa only [le,Bool.or_eq_true,decide_eq_true_eq] using le_total (volume a) (volume b)
  exact ⟨_,List.mergeSort_perm l le,by
    simpa only [le,IncreasingBlocks,decide_eq_true_eq] using List.pairwise_mergeSort ht hu l⟩

def WithinBlocks (l : List (List Factor)) (V : ℝ) :=
  ∀ a ∈ l, 1 ≤ volume a ∧ volume a ≤ V

theorem WithinBlocks.rest (h : WithinBlocks (L₁::L₀) V) : WithinBlocks L₀ V :=
  fun _ ha => h _ (.tail _ ha)

theorem WithinBlocks.one (h : WithinBlocks L₀ V) : 1 ≤ volume L₀.flatten := by
  induction L₀ with
  | nil => simp [volume]
  | cons a l ih =>
    rw [List.flatten_cons,volume_append]
    exact one_le_mul_of_one_le_of_one_le (h a (by simp)).1 (ih h.rest)

/-- The three groups may be empty. Their pair lengths satisfy
one of the two second moment criteria in Section 9. -/
def Triple (T V W₀ : ℝ) (G₁ : List Factor) :=
  ∃ a b c : List Factor, G₁.Perm (a++(b++c)) ∧ Fits T V W₀ (volume a) (volume b) (volume c)

theorem Triple.change (h : Triple T V W₀ G₁) (hp : G₁.Perm G₂) : Triple T V W₀ G₂ := by
  obtain ⟨a,b,c,hp',h₀⟩ := h
  exact ⟨a,b,c,hp.symm.trans hp',h₀⟩

theorem four_blocks (hc : Capacity T V W₀)
    (h : WithinBlocks [L₁,L₂,L₃,L₄] V) (ho : IncreasingBlocks [L₁,L₂,L₃,L₄])
    (hu : volume [L₁,L₂,L₃,L₄].flatten ≤ T) :
    Triple T V W₀ [L₁,L₂,L₃,L₄].flatten := by
  have hp : [L₁,L₂,L₃,L₄].Perm [L₄,L₃,L₁,L₂] := by
    have a : ([L₁,L₂]++[L₃,L₄]).Perm ([L₃,L₄]++[L₁,L₂]) := List.perm_append_comm
    exact a.trans (List.Perm.swap _ _ _)
  have hh := (volume_perm hp.flatten).symm.le.trans hu
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,volume_append] at hh
  have h₁ := (h L₁ (by simp)).1
  have h₂ := (h L₂ (by simp)).1
  have h₃ := (h L₃ (by simp)).1
  have h₄ := (h L₄ (by simp)).1
  refine ⟨L₄,L₃,L₁++L₂,by simpa using hp.flatten,?_⟩
  rw [volume_append]
  exact hc.four_groups h₄ h₃ (one_le_mul_of_one_le_of_one_le h₁ h₂)
    (ho.rest.rest.bound (by simp)) (h L₄ (by simp)).2
    (mul_le_mul (ho.bound (by simp)) (ho.rest.bound (by simp))
      (zero_le_one.trans h₂) (zero_le_one.trans h₄)) (by rwa [mul_assoc])

theorem five_blocks (hc : Capacity T V W₀) (h : WithinBlocks [L₁,L₂,L₃,L₄,L₅] V)
    (ho : IncreasingBlocks [L₁,L₂,L₃,L₄,L₅]) (hi : V < volume L₁ * volume L₂)
    (hu : volume [L₁,L₂,L₃,L₄,L₅].flatten ≤ T) :
    Triple T V W₀ [L₁,L₂,L₃,L₄,L₅].flatten := by
  have h₂ := zero_le_one.trans (h L₂ (by simp)).1
  have h₃ := zero_le_one.trans (h L₃ (by simp)).1
  have h₄ := zero_le_one.trans (h L₄ (by simp)).1
  have h₅ := zero_le_one.trans (h L₅ (by simp)).1
  have h' : V ≤ volume L₃ * volume L₄ := hi.le.trans
    (mul_le_mul (ho.bound (by simp)) (ho.rest.bound (by simp)) h₂ h₃)
  refine ⟨L₁++L₂,L₃++L₄,L₅,by simp,?_⟩
  rw [volume_append,volume_append]
  refine hc.five_groups hi.le h' (h L₅ (by simp)).1 ?_ ?_
  · rw [show (4:ℕ) = 2+2 by decide,pow_add,sq]
    exact mul_le_mul (mul_le_mul (ho.bound (by simp)) (ho.rest.bound (by simp)) h₂ h₅)
      (mul_le_mul (ho.rest.rest.bound (by simp)) (ho.rest.rest.rest.bound (by simp)) h₄ h₅)
      (mul_nonneg h₃ h₄) (mul_self_nonneg _)
  · simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,volume_append,mul_assoc]
      using hu

theorem six_blocks (hc : Capacity T V W₀)
    (h : WithinBlocks (L₁::L₂::L₃::L₄::L₅::L₆::L₀) V)
    (ho : IncreasingBlocks (L₁::L₂::L₃::L₄::L₅::L₆::L₀)) (hi : V < volume L₁ * volume L₂)
    (hu : volume (L₁::L₂::L₃::L₄::L₅::L₆::L₀).flatten ≤ T) : False := by
  have ha := zero_le_one.trans (h L₂ (by simp)).1
  have hb := zero_le_one.trans (h L₃ (by simp)).1
  have hd := zero_le_one.trans (h L₅ (by simp)).1
  have h₂ : V < volume L₃ * volume L₄ := hi.trans_le
    (mul_le_mul (ho.bound (by simp)) (ho.rest.bound (by simp)) ha hb)
  have h₃ : V < volume L₅ * volume L₆ := hi.trans_le
    (mul_le_mul (ho.bound (by simp)) (ho.rest.bound (by simp)) ha hd)
  have hv := zero_lt_one.trans_le hc.pos
  have h₁' := hv.trans hi
  have h₂' := hv.trans h₂
  have h₃' := hv.trans h₃
  have hg := h.rest.rest.rest.rest.rest.rest.one
  refine hc.six_groups hi h₂ h₃ ?_
  refine (le_mul_of_one_le_right (by positivity) hg).trans ?_
  simpa only [List.flatten_cons,volume_append,mul_assoc] using hu

end
end PrimeVariance.IntervalPair
