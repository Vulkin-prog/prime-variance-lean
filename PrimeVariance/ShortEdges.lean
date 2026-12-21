module

public import PrimeVariance.GridVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Edge variation for a moving short cutoff -/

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

open MeasureTheory

open Vaughan Smooth
variable {h l₀ v₀ p₀ u₀ s₀ N₀ t₁ : ℕ} {k₀ : ℤ} {U₀ : Finset ℤ}

open Exc

/-- Two uniform variation estimates. No factor involving the centre occurs. -/
structure VariationData (Φ : 𝓢(ℝ,ℂ)) (A : ℝ) : Prop where
  nn : 0 ≤ A
  one : GridVariation Φ A
  two : ∀ u : ℝ, |u| ≤ 1 → GridVariation (fun x => Φ x - Φ (x+u)) (A*|u|)

theorem variation_data (hΦ : Cutoff Φ 1) : ∃ A, VariationData Φ A := by
  obtain ⟨C,hC,h₁,h₂⟩ := regular_shifts Φ
  refine ⟨4*C, by positivity, ?_, ?_⟩
  · have hh : Regular Φ C := by simpa using h₁ 0
    apply GridVariation.of_regular hh
    intro x hx
    obtain ⟨hl,hu⟩ := hΦ _ hx
    constructor <;> linarith
  · intro u hu
    have hh : Regular (fun x => Φ x - Φ (x+u)) (C*|u|) := by simpa using h₂ 0 u
    rw [mul_assoc]
    apply GridVariation.of_regular hh
    intro x hx
    rw [abs_le] at hu
    by_cases hz : Φ x = 0
    · obtain ⟨hl,hi⟩ := hΦ (x+u) (fun he => hx (by simp [hz,he]))
      constructor <;> linarith
    · obtain ⟨hl,hi⟩ := hΦ _ hz
      constructor <;> linarith

def squeezed (Φ : 𝓢(ℝ,ℂ)) (hx : 0 < X) (hz : 0 < Z) :=
  shift (dilate Φ (div_pos hx hz).ne') 1

theorem squeezed_cutoff (hx : 0 < X) (hz : 0 < Z) (hZX : Z ≤ X) (hΦ : Cutoff Φ 1) :
    Cutoff (squeezed Φ hx hz) 2 := by
  intro t ht
  simp only [squeezed,shift_apply,dilate_apply] at ht
  obtain ⟨hl,hu⟩ := hΦ _ ht
  have he := (one_le_div hz).mpr hZX
  have ht' := pos_of_mul_pos_right hl (div_pos hx hz).le
  exact ⟨by linarith, by nlinarith⟩

def argument (c : Sign) (X Z : ℝ) (i : ℕ) (x : ℝ) :=
  (X/Z)*((x - displacement c X i) - 1)

theorem argument_incr (hx : 0 < X) (hz : 0 < Z) :
    Monotone (argument c X Z i) := by
  intro x y he
  unfold argument
  gcongr

theorem line_apply (hx : 0 < X) (hz : 0 < Z) (x : ℝ) :
    line c f (squeezed Φ hx hz) X i x = f i * Φ (argument c X Z i x) := rfl

theorem VariationData.next (hΦ : VariationData Φ A) (hx : 0 < X) (hz : 1 ≤ Z)
    (hj : ‖f j‖ ≤ D) (c : Sign) :
    GridVariation (line c f (squeezed Φ hx (zero_lt_one.trans_le hz)) X j -
        line c f (squeezed Φ hx (zero_lt_one.trans_le hz)) X (j+1) : 𝓢(ℝ,ℂ))
      (A * (‖f (j+1) - f j‖ + D*(1/Z))) := by
  have hz' := zero_lt_one.trans_le hz
  let u := (X/Z) * (displacement c X j - displacement c X (j+1))
  have hu : |u| = 1/Z := by
    unfold u
    rw [abs_mul,abs_of_pos (div_pos hx hz'),displacement_diff hx]
    field_simp
  have hu' : |u| ≤ 1 := hu.trans_le ((div_le_iff₀ hz').mpr (by linarith))
  have he (x : ℝ) : argument c X Z j x + u = argument c X Z (j+1) x := by
    unfold argument u; ring
  have h₁ := (hΦ.one.comp (argument_incr (i := j+1) (c := c) hx hz')).scale (f j-f (j+1))
  have h₂ := ((hΦ.two u hu').comp (argument_incr (i := j) (c := c) hx hz')).scale (f j)
  have he' := h₁.add h₂
  simp only [he,hu] at he'
  have hfun : ⇑(line c f (squeezed Φ hx hz') X j -
        line c f (squeezed Φ hx hz') X (j+1) : 𝓢(ℝ,ℂ)) =
      (fun x => (f j - f (j+1))*Φ (argument c X Z (j+1) x)) +
      (fun x => f j*(Φ (argument c X Z j x) - Φ (argument c X Z (j+1) x))) := by
    funext x
    simp only [sub_apply,line_apply,Pi.add_apply]
    ring
  rw [hfun]
  refine he'.mono ?_
  have hA := hΦ.nn
  rw [norm_sub_rev (f j)]
  linarith only [mul_le_mul_of_nonneg_right hj (show 0 ≤ A*(1/Z) by positivity)]



theorem edge_total_on {a : ℕ → ℝ} (hA : 0 ≤ A)
    (h : (∑ j ∈ Ico (o+1) p, a j) + B ≤ A) :
    (∑ j ∈ Ioc o p, if j = p then B else a j) ≤ A := by
  by_cases hp : o+1 ≤ p
  · rw [show Ioc o p = Ico (o+1) (p+1) by ext; simp, sum_Ico_succ_top hp]
    convert h using 2
    · exact sum_congr rfl fun j hj => ite_eq_right (mem_Ico.mp hj).2.ne
    · exact ite_eq_left rfl
  · rw [Ioc_eq_empty_of_le (by omega : p ≤ o),sum_empty]; exact hA

theorem VariationData.edges (hΦ : VariationData Φ A) (hz : 1 ≤ Z) (hzx : Z ≤ X)
    (hd : 0 ≤ D) (hf : Samples ⌊X⌋₊ ⌊X+Z⌋₊ f D) (c : Sign) :
    ∃ b : ℕ → ℝ, (∀ i ∈ interval X Z, 0 ≤ b i) ∧ (∑ i ∈ interval X Z, b i) ≤ 5*D ∧
      ∀ i ∈ interval X Z, GridVariation (edge ⌊X+Z⌋₊
        (line c f (squeezed Φ ((zero_lt_one.trans_le hz).trans_le hzx)
          (zero_lt_one.trans_le hz)) X) i : 𝓢(ℝ,ℂ)) (A*b i) := by
  have hz' := zero_lt_one.trans_le hz
  have hx := hz'.trans_le hzx
  let a (i : ℕ) := ‖f (i+1)-f i‖ + D*(1/Z)
  refine ⟨fun i => if i = ⌊X+Z⌋₊ then D else a i,fun _ _ => ?_,?_,?_⟩
  · dsimp only [a]; split <;> positivity
  · apply edge_total_on (by positivity)
    unfold a
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    have hn : ((Ico (⌊X⌋₊+1) ⌊X+Z⌋₊).card:ℝ) ≤ 3*Z := by
      have hh := (short_grid hz hzx).card
      rw [one_mul] at hh
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hh
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      exact mem_Ioc.mpr ⟨hl,hu.le⟩
    refine (add_le_add_left (add_le_add hf.variation
      (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ D*(1/Z)))) _).trans_eq ?_
    field_simp
    ring
  · intro j hj
    have hs := hf.sup j hj
    dsimp only [edge]
    split
    · have h₁ := (hΦ.one.comp (argument_incr (i := j) (c := c) hx hz')).scale (f j)
      exact h₁.mono (by rw [mul_comm A]; exact mul_le_mul_of_nonneg_right hs hΦ.nn)
    · exact hΦ.next hx hz hs c

theorem short_edge_sum {α : Type*} [AddCommGroup α] (g : ℕ → α) (hi : i ∈ Ioc o p) :
    ∑ j ∈ Ioc o p with i ≤ j, edge p g j = g i := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  rw [show (Ioc o p).filter (fun j => i ≤ j) = (Icc 1 p).filter (fun j => i ≤ j) by
        ext; simp; omega,edge_sum _ (mem_Icc.mpr ⟨by omega,hu⟩)]

theorem short_line (hx : 0 < X) (hz : 0 < Z) (k : ℤ) :
    line c f (squeezed Φ hx hz) X i (k/(X/r)) =
      joint c r f (translate Φ X Z) i k := by
  rw [line_apply,joint,translate,argument,displacement]
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,div_div_eq_mul_div]
  congr 2
  field_simp
  ring

theorem short_edge_identity (hx : 0 < X) (hz : 0 < Z) (hn : n ∈ interval X Z) (k : ℤ) :
    joint c r f (translate Φ X Z) n k =
      ∑ j ∈ interval X Z with n ≤ j,
        edge ⌊X+Z⌋₊ (line c f (squeezed Φ hx hz) X) j (k / (X/r)) := by
  rw [← _root_.sum_apply,interval,short_edge_sum _ hn,short_line]

end Height

end
end PrimeVariance
