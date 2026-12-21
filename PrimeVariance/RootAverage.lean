module

public import PrimeVariance.Expansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite phase averages and exact orthogonality -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Gaussian

open Complex (I exp)
open scoped Topology Real
variable {H Y L X C D A B x y u v r a b : ℝ} {w W Φ : 𝓢(ℝ, ℂ)} {k n p q : ℕ}
variable {σ τ : Equiv.Perm (Fin k)}
variable {ι : Type*} {δ : ℝ} {a₁ a₂ b₁ b₂ z t : ℂ}

/-- Complex-valued expectation on a finite sample space. -/
def avg {ι : Type*} [Fintype ι] (f : ι → ℂ) := (∑ i, f i) / Fintype.card ι

section Avg
variable [Fintype ι] {f g : ι → ℂ}
theorem avg_congr (h : ∀ i, f i = g i) : avg f = avg g := congrArg avg (funext h)

theorem avg_const (ι : Type*) [Fintype ι] [Nonempty ι] (z : ℂ) :
    avg (fun _ : ι => z) = z := by
  have hc := Fintype.card_pos (α := ι)
  simp only [avg,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _
    (by positivity : (Fintype.card ι:ℂ) ≠ 0)]

theorem avg_add (f g : ι → ℂ) :
    avg (fun i => f i + g i) = avg f + avg g := by rw [avg,sum_add_distrib,add_div]; rfl

theorem avg_sub (f g : ι → ℂ) :
    avg (fun i => f i - g i) = avg f - avg g := by rw [avg,sum_sub_distrib,sub_div]; rfl

theorem avg_left (z : ℂ) (f : ι → ℂ) : avg (fun i => z * f i) = z * avg f := by
  rw [avg,← mul_sum,mul_div_assoc]; rfl

theorem avg_right (f : ι → ℂ) (z : ℂ) : avg (fun i => f i * z) = avg f * z := by
  rw [avg,← sum_mul,← div_mul_eq_mul_div]; rfl

theorem avg_div (f : ι → ℂ) (z : ℂ) : avg (fun i => f i / z) = avg f / z := by
  simpa only [div_eq_mul_inv] using avg_right f z⁻¹

theorem avg_conj (f : ι → ℂ) : avg (fun i => conj (f i)) = conj (avg f) := by
  simp only [avg,map_div₀,map_sum,map_natCast]

theorem avg_sum {α : Type*} (s : Finset α) (F : ι → α → ℂ) :
    avg (fun i => ∑ j ∈ s, F i j) = ∑ j ∈ s, avg (fun i => F i j) := by
  simp only [avg,← sum_div]
  rw [sum_comm]

theorem avg_norm [Nonempty ι] (h : ∀ i, ‖f i‖ ≤ B) : ‖avg f‖ ≤ B := by
  have hc := Fintype.card_pos (α := ι)
  rw [avg,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity)]
  simpa only [sum_const,nsmul_eq_mul,card_univ,mul_comm B] using
    (norm_sum_le univ f).trans (sum_le_sum (fun i _ => h i))

theorem avg_approx [Nonempty ι] (h : ∀ i, ‖f i - z‖ ≤ B) : ‖avg f - z‖ ≤ B := by
  have he := avg_norm (f := fun i => f i - z) h
  rwa [avg_sub,avg_const] at he

theorem avg_prod [DecidableEq ι] {α : Type*} [Fintype α] (f : ι → α → ℂ) :
    avg (fun x : ι → α => ∏ i, f i (x i)) = ∏ i, avg (f i) := by
  simp only [avg,prod_div_distrib,Fintype.prod_sum,prod_const,card_univ,Fintype.card_fun,
    Nat.cast_pow]
end Avg

variable {m : ℕ} [NeZero m]
def root (x : ZMod m) := ZMod.stdAddChar x

@[simp] theorem root_norm (x : ZMod m) : ‖root x‖ = 1 := by
  rw [root,ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

@[simp] theorem root_conj (x : ZMod m) : root x * conj (root x) = 1 := by
  rw [mul_comm,Complex.conj_mul',root_norm]
  norm_num

theorem avg_char (a : ZMod m) :
    avg (fun x : ZMod m => root (a*x)) = if a = 0 then 1 else 0 := by
  by_cases ha : a = 0
  · subst a
    simp [root,avg_const]
  · have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar m ha)
    simp only [AddChar.mulShift_apply] at h
    rw [avg,ite_eq_right ha]
    unfold root
    rw [h,zero_div]

theorem root_pow (x : ZMod m) (a : ℕ) : root x ^ a = root ((a:ZMod m)*x) := by
  rw [root,root,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]

theorem root_orthogonal {a b : ℕ} (ha : a < m) (hb : b < m) :
    avg (fun x : ZMod m => root x ^ a * conj (root x ^ b)) = if a = b then 1 else 0 := by
  have he (x : ZMod m) : root x ^ a * conj (root x ^ b) = root (((a:ZMod m)-(b:ZMod m))*x) := by
    rw [root_pow,root_pow,sub_mul,sub_eq_add_neg,root,root,root,AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj]
  simp_rw [he]
  have hc : (a:ZMod m) - (b:ZMod m) = 0 ↔ a=b := by
    rw [sub_eq_zero]
    constructor
    · intro hab
      simpa only [ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hb] using congrArg ZMod.val hab
    · rintro rfl; rfl
  simp only [avg_char,hc]

theorem root_mean (hm : 2 < m) : avg (root (m := m)) = 0 := by
  simpa using root_orthogonal (a := 1) (b := 0) (m := m) (by omega) (by omega)

theorem root_square_mean (hm : 2 < m) : avg (fun x : ZMod m => root x ^ 2) = 0 := by
  simpa using root_orthogonal (a := 2) (b := 0) (m := m) hm (by omega)


end Gaussian

end
end PrimeVariance
