module

public import PrimeVariance.Columns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A smooth factor depending on both the shift and the modulus -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Mixed

namespace Exc

variable {X K P B R H A α : ℝ} {a e t h N j r : ℕ} {S U : Finset ℕ}
  {z : ∀ s : ℕ, DC (s*a) → ℂ} {W : ℝ → ℂ}

def sweep (S : Finset ℕ) (z : ∀ s : ℕ, DC (s*a) → ℂ)
    (H : ℝ) (m h j : ℕ) (w : ℕ → ℂ) (r : ℕ) :=
  ∑ s ∈ S, ∑ χ ∈ primitive (s*a), amp z H m h j w s χ * conj (χ r)

theorem sweep_sum {ι : Type*} (I : Finset ι) (w : ι → ℕ → ℂ) (r : ℕ) (m : ℕ) :
    sweep S z H m h j (∑ i ∈ I, w i) r = ∑ i ∈ I, sweep S z H m h j (w i) r := by
  simp only [sweep,amp,shortSum,Finset.sum_apply,sum_mul,mul_sum]
  rw [sum_comm (s := I)]
  apply sum_congr rfl
  intro s _
  rw [sum_comm (s := I)]
  apply sum_congr rfl
  intro χ _
  rw [sum_comm (s := I)]

theorem sweep_edges (hr : r ∈ initial R) (G : ℕ → ℕ → ℂ) (m : ℕ) :
    sweep S z H m h j (G r) r =
      ∑ i ∈ initial R, if r ≤ i then sweep S z H m h j (edge ⌊R⌋₊ G i) r else 0 := by
  rw [← sum_filter,← sweep_sum,initial,edge_sum _ hr]

theorem Dual.sweep (d : Dual X K P B R H N a e t h S z)
    (hj : j ∈ Icc 1 N) (hw : Regular W A) (hu : Within U R) (hα : |α| * R * H ≤ 8) :
    (∑ r ∈ U, ‖Exc.sweep S z H (e*t) h j (plane W α r) r‖^2) ≤
      (80*A)^2 * budget K B P R H e t := by
  obtain ⟨c,hc,hs,hb⟩ := hw.columns d.H_one d.R_one hα
  have hr (r : ℕ) (h : r ∈ U) : r ∈ initial R := (mem_initial
    (zero_le_one.trans d.R_one) _).mpr (hu _ h)
  apply le_trans (b := ∑ r ∈ U, ‖∑ i ∈ initial R, if r ≤ i then
    Exc.sweep S z H (e*t) h j (edge ⌊R⌋₊ (plane W α) i) r else 0‖^2)
  · exact sum_le_sum fun r h => le_of_eq (by rw [sweep_edges (hr _ h)])
  apply sum_sq_le d.budget_nn hc hs
  intro i hi
  apply le_trans _ (d.sieve hj (hb i hi) hu)
  refine sum_le_sum fun r _ => ?_
  split
  · exact le_rfl
  · rw [norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity

/-- After taking a prefix in the prime variable, the remaining function W
may depend on the endpoint of that prefix. -/
def packet (S : Finset ℕ) (z : ∀ s : ℕ, DC (s*a) → ℂ)
    (H : ℝ) (m h N : ℕ) (α : ℝ) (F : ℕ → ℝ → ℂ) (r : ℕ) :=
  ∑ s ∈ S, ∑ χ ∈ primitive (s*a), z s χ *
    (∑ n ∈ Icc 1 N, ((Λ n : ℂ) * χ n) * shortSum H m h (plane (F n) α r) χ) *
    conj (χ r)

theorem packet_edges (F : ℕ → ℝ → ℂ) (m : ℕ) :
    packet S z H m h N α F r =
      ∑ j ∈ Icc 1 N, sweep S z H m h j (plane (edge N F j) α r) r := by
  unfold packet sweep
  rw [sum_comm (s := Icc 1 N) (t := S)]
  apply sum_congr rfl
  intro s _
  rw [sum_comm (s := Icc 1 N) (t := primitive (s*a))]
  apply sum_congr rfl
  intro χ _
  let w (n : ℕ) := shortSum H m h (plane (F n) α r) χ
  have he (j : ℕ) : edge N w j = shortSum H m h (plane (edge N F j) α r) χ := by
    unfold edge
    split
    · rfl
    · simp only [w,shortSum,plane,Pi.sub_apply,sub_mul,sum_sub_distrib]
  have ha := by_prefix N w (fun n => (Λ n : ℂ) * χ n)
  simp_rw [mul_comm (w _) ((Λ _ : ℂ) * _), he] at ha
  change z s χ * (∑ n ∈ Icc 1 N, ((Λ n : ℂ) * χ n) * w n) * conj (χ r) = _
  rw [ha,mul_sum,sum_mul]
  exact sum_congr rfl fun j _ => by unfold amp twist; ring

theorem Dual.packet (d : Dual X K P B R H N a e t h S z)
    (F : ℕ → ℝ → ℂ) {c : ℕ → ℝ} (hc : ∀ i ∈ Icc 1 N, 0 ≤ c i)
    (hs : ∑ i ∈ Icc 1 N, c i ≤ A) (hf : ∀ i ∈ Icc 1 N, Regular (edge N F i) (c i))
    (hu : Within U R) (hα : |α| * R * H ≤ 8) :
    (∑ r ∈ U, ‖Exc.packet S z H (e*t) h N α F r‖^2) ≤ (80*A)^2 * budget K B P R H e t := by
  simp_rw [packet_edges]
  refine sum_sq_le d.budget_nn (a := fun j => 80*c j)
    (fun j hj => mul_nonneg (by norm_num) (hc j hj)) ?_
    (fun j hj => d.sweep hj (hf j hj) hu hα)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

end Exc

end Mixed

end
end PrimeVariance
