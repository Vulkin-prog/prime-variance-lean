module

public import PrimeVariance.DividedShifts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the separated arithmetic weights on a conductor band -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Vaughan

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι : Type*} {F : Finset ι} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {J : ι → ℕ → ℕ → ℂ}
variable {W Φ : 𝓢(ℝ, ℂ)}
variable {A₀ B₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ}
variable {h l₀ v₀ p₀ u₀ t₀ s₀ N₀ : ℕ} {k₀ : ℤ}

open Exc Smooth


def liftDivisors (m : ℕ) (C B : ℝ) (F : ℕ → ℝ) :=
  C * ∑ h ∈ m.divisors, B * ∑ g ∈ (m/h).divisors, F (g*h)

theorem lift_sum {m : ℕ} (C B : ℝ) (F : Finset ι) (G : ι → ℕ → ℝ) :
    ∑ i ∈ F, liftDivisors m C B (G i) = liftDivisors m C B (fun l => ∑ i ∈ F, G i l) := by
  unfold liftDivisors
  rw [← mul_sum,sum_comm]
  exact congrArg (C * ·) (sum_congr rfl fun h _ => by rw [← mul_sum,sum_comm])

theorem lift_mul (C B x : ℝ) (G : ℕ → ℝ) :
    x * liftDivisors m C B G = liftDivisors m C B (fun l => x * G l) := by
  simp only [liftDivisors,mul_sum]
  exact sum_congr rfl fun h _ => sum_congr rfl fun g _ => by ring

theorem lift_le (hT : Bounds T K) (hm : 0 < m) (hmT : (m:ℝ) ≤ T^2)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hd : 0 ≤ D) {G : ℕ → ℝ} (hg : ∀ l, 0 < l → G l ≤ D) :
    liftDivisors m C B G ≤ C * (K * (B * (K * D))) := by
  have hk := hT.pos
  refine mul_le_mul_of_nonneg_left ?_ hc
  calc
    _ ≤ ∑ _ ∈ m.divisors, B*(K*D) := by
      refine sum_le_sum fun h hh => mul_le_mul_of_nonneg_left ?_ hb
      have hh' := Nat.pos_of_mem_divisors hh
      have hm' := Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hh)) hh'
      have hn := (Nat.cast_le.mpr (Nat.div_le_self m h)).trans hmT
      exact (sum_le_sum fun g hg' => hg _ (Nat.mul_pos (Nat.pos_of_mem_divisors hg') hh')).trans
        (by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (hT.tau hm' hn) hd)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hT.tau hm hmT) (by positivity)

def costRow (r e u t a j : ℕ) (b : ℕ → ℂ) (W : 𝓢(ℝ,ℂ)) (H : ℝ) (i : ℕ) :=
  ∑ χ ∈ primitive (i*a), ‖twist (initial j) Λ χ‖ * ‖cellWeight r e u i t b W H χ‖

theorem Band.cost [NeZero e] [NeZero a] (hs : Band s S a e)
    (hw : Compact W) (hH : 0 < H) (ht : Squarefree t₀) (hT : Bounds T K) (heT : (e:ℝ) ≤ T)
    (hb : ∀ i ∈ s, ‖prefactor u₀ i t₀ b‖ ≤ C) :
    ∑ i ∈ s, costRow r e u₀ t₀ a j b W H i ≤
      liftDivisors (e*t₀) C (K/e) (fun l => pairing s a j W (H/l)) := by
  unfold pairing
  rw [← lift_sum]
  refine sum_le_sum fun i hi => ?_
  have : NeZero i := hs.pos ⟨i,hi⟩
  rw [← lift_sum]
  refine sum_le_sum fun χ _ => ?_
  rw [← lift_mul]
  exact mul_le_mul_of_nonneg_left
    (cellWeight_le hw hH (hs.conductor i hi) (NeZero.pos e) ht hT heT (hb i hi) χ) (norm_nonneg _)

theorem cost_term [NeZero (i*a)] (r e u t : ℕ) (f b : ℕ → ℂ) (Φ : 𝓢(ℝ,ℂ)) (X : ℝ)
    (c : Sign) (N : ℕ) :
    ‖term r e u a (shiftsBox (4*(X/r))) c (Icc 1 N) (mangoldtWeight f) (translate Φ 0 X) b i t‖ ≤
      ∑ j ∈ Icc 1 N, costRow r e u t a j b (edge N (line c f Φ X) j) (X/r) i := by
  rw [term_eq (z := fun j k => edge N (line c f Φ X) j (k / (X/r)))
    (fun _ hn k _ => edge_identity c f Φ X hn k)]
  unfold costRow
  rw [sum_comm (s := Icc 1 N)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (phase_le χ)).trans
    ((norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_))
  have hj' := (mem_Icc.mp hj).2
  rw [norm_mul,show (Icc 1 N).filter (fun n => n ≤ j) = initial j by
    rw [init_eq]; ext; simp; omega]
  exact le_rfl

end Vaughan


end
end PrimeVariance
