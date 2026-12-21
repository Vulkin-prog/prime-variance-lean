module

public import PrimeVariance.Sweep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounded variation in the prime summation variable -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

namespace Exc

variable {X K P B R H A α : ℝ} {a e t h N j r : ℕ} {S U : Finset ℕ}
  {z : ∀ s : ℕ, DC (s*a) → ℂ} {W : ℝ → ℂ}

open scoped SchwartzMap
variable {C D Z : ℝ} {f : ℕ → ℂ} {Φ : 𝓢(ℝ, ℂ)}

def sectionAt (c : Sign) (f : ℕ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (Z : ℝ) (n : ℕ) (x : ℝ) :=
  f n * Φ (x+(orient c n : ℝ)/Z)

structure SmoothSize (Φ : 𝓢(ℝ, ℂ)) (C : ℝ) : Prop where
  nn : 0 ≤ C
  section_bound : ∀ u : ℝ, Regular (fun x => Φ (x+u)) C
  change : ∀ u v : ℝ, Regular (fun x => Φ (x+u) - Φ (x+v)) (C*|u-v|)

theorem smooth_size (Φ : 𝓢(ℝ, ℂ)) : ∃ C : ℝ, SmoothSize Φ C := by
  obtain ⟨C,hc,hs,hd⟩ := regular_shifts Φ
  exact ⟨C,hc,hs,hd⟩

theorem SmoothSize.next (h : SmoothSize Φ C) (c : Sign) (hZ : 0 < Z)
    (j : ℕ) (hj : ‖f j‖ ≤ D) :
    Regular (sectionAt c f Φ Z j - sectionAt c f Φ Z (j+1))
      (‖f (j+1) - f j‖*C + D*(C*(1/Z))) := by
  let y (i : ℕ) := (orient c i : ℝ)/Z
  have he : |y j - y (j+1)| = 1/Z := by
    have hu : |(orient c j : ℝ) - (orient c (j+1) : ℝ)| = 1 := by
      cases c <;> simp [orient]
    rw [show y j - y (j+1) = ((orient c j : ℝ) - (orient c (j+1) : ℝ))/Z by
      rw [sub_div],abs_div,hu,abs_of_pos hZ]
  have hw := (h.change (y j) (y (j+1))).mul hj
  rw [he] at hw
  have hv := (h.section_bound (y (j+1))).mul
    (le_of_eq (norm_sub_rev (f j) (f (j+1))))
  have hf : sectionAt c f Φ Z j - sectionAt c f Φ Z (j+1) =
      fun x => (f j-f (j+1))*Φ (x+y (j+1)) + f j*(Φ (x+y j)-Φ (x+y (j+1))) := by
    funext x
    simp only [Pi.sub_apply,sectionAt,y]
    ring
  rw [hf]
  exact hv.add hw

theorem SmoothSize.edges (h : SmoothSize Φ C) (c : Sign) (hZ : 0 < Z)
    (hf : Samples 0 N f D) (hN : (N:ℝ) ≤ 2*Z) :
    ∃ b : ℕ → ℝ, (∀ i ∈ Icc 1 N, 0 ≤ b i) ∧ (∑ i ∈ Icc 1 N, b i) ≤ 4*D*C ∧
      ∀ i ∈ Icc 1 N, Regular (edge N (sectionAt c f Φ Z) i) (b i) := by
  have hc := h.nn
  have hd := hf.nonneg
  let a (i : ℕ) := ‖f (i+1)-f i‖*C + D*(C*(1/Z))
  refine ⟨fun i => if i = N then D*C else a i,fun _ _ => ?_,?_,?_⟩
  · dsimp only [a]
    split <;> positivity
  · apply edge_total (by positivity)
    unfold a
    rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul,Nat.card_Ico]
    have hn := (Nat.cast_le.mpr (Nat.sub_le N 1)).trans hN
    have hv : ∑ i ∈ Ico 1 N, ‖f (i+1) - f i‖ ≤ D := hf.variation
    apply (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right hv hc)
      (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ D*(C*(1/Z))))) _).trans_eq
    field_simp
    ring
  · intro j hj
    have hs := hf.sup j (mem_Ioc.mpr (mem_Icc.mp hj))
    dsimp only [edge]
    split
    · exact (h.section_bound _).mul hs
    · exact h.next c hZ j hs

theorem Dual.smooth (d : Dual X K P B R H N a e t h S z) (hΦ : SmoothSize Φ C)
    (c : Sign) (hZ : 0 < Z) (hf : Samples 0 N f D) (hN : (N:ℝ) ≤ 2*Z)
    (hK : 4*D*C ≤ K) (hu : Within U R) (hα : |α| * R * H ≤ 8) :
    (∑ r ∈ U, ‖Exc.packet S z H (e*t) h N α (sectionAt c f Φ Z) r‖^2) ≤
      (80*K)^2 * budget K B P R H e t := by
  obtain ⟨b,hb,hs,he⟩ := hΦ.edges c hZ hf hN
  exact d.packet _ hb (hs.trans hK) he hu hα


end Exc

end Mixed

end
end PrimeVariance
