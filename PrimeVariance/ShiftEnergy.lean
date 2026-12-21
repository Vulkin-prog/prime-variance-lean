module

public import PrimeVariance.ShiftCongruence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The fourth moment on short translated intervals -/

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
variable {h b₁ b₂ l₁ l₂ r₁ r₂ : ℕ}

def side (m : ℕ) (f : ℕ → ℂ) :=
  ∑ h ∈ Ioc 0 m, ∑ i ∈ Ioc 0 m, if i+h ≤ m then f (i+h) * conj (f i) else 0

theorem side_eq (m : ℕ) (f : ℕ → ℂ) :
    side m f = ∑ i ∈ Ioc 0 m, ∑ j ∈ Ioc 0 m, if i < j then f j * conj (f i) else 0 := by
  rw [side,sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter,← sum_filter]
  refine sum_nbij' (i+·) (·-i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals simp only [mem_filter,mem_Ioc]; intros; omega

theorem norm_sq_side (m : ℕ) (f : ℕ → ℂ) :
    ((‖∑ i ∈ Ioc 0 m, f i‖ : ℝ) : ℂ)^2 =
      (∑ i ∈ Ioc 0 m, f i * conj (f i)) + side m f + conj (side m f) := by
  rw [← Complex.mul_conj',side_eq,map_sum,sum_mul]
  have hc : conj (∑ i ∈ Ioc 0 m, ∑ j ∈ Ioc 0 m, if i < j then f j * conj (f i) else 0) =
      ∑ i ∈ Ioc 0 m, ∑ j ∈ Ioc 0 m, if j < i then f j * conj (f i) else 0 := by
    simp only [map_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_comm]
  rw [hc]
  simp only [mul_sum]
  rw [sum_comm (s := Ioc 0 m) (t := Ioc 0 m) (f := fun i j => f i * conj (f j))]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [show f i * conj (f i) =
    ∑ j ∈ Ioc 0 m, if i = j then f j * conj (f i) else 0 from (by simp [hi])]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with ht|rfl|ht
  · simp [ht,ht.ne,ht.not_gt]
  · simp
  · simp [ht,ht.ne',ht.not_gt]

theorem fourth_side (hf : ∀ i ∈ Ioc 0 m, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ Ioc 0 m, f i‖^4 ≤ 2*m^2 + 8*‖side m f‖^2 := by
  have hh : ‖∑ i ∈ Ioc 0 m, f i * conj (f i)‖ ≤ (m : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h := sum_le_card_nsmul (Ioc 0 m) (fun i => ‖f i * conj (f i)‖) 1
      (fun i hi => by rw [norm_mul,Complex.norm_conj,← sq]
                      exact pow_le_one₀ (norm_nonneg _) (hf i hi))
    simpa using h
  have he : ‖∑ i ∈ Ioc 0 m, f i‖^2 ≤ (m:ℝ) + 2*‖side m f‖ := by
    have hc := congrArg norm (norm_sq_side m f)
    rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hc
    rw [hc,two_mul,← add_assoc]
    exact (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add_left hh _)) (Complex.norm_conj _).le)
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  nlinarith [sq_nonneg ((m:ℝ)-2*‖side m f‖),pow_le_pow_left₀ (sq_nonneg _) he 2]

variable [NeZero q]

theorem all_bound (x y : ZMod q) :
    ‖gram univ x y‖ ≤ if x = y then (q:ℝ) else 0 := by
  by_cases hx : IsUnit x
  · have hs : gram univ x y = if x = y then (q.totient : ℂ) else 0 := by
      simpa only [gram,char_inv _ x hx] using
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ hx y
    rw [hs]
    split_ifs
    · rw [Complex.norm_natCast]
      exact Nat.cast_le.mpr (Nat.totient_le q)
    · simp
  · have he : gram univ x y = 0 := sum_eq_zero fun χ _ => by simp [χ.map_nonunit hx]
    rw [he,norm_zero]
    split_ifs <;> positivity


omit [NeZero q] in
theorem switch_square {ι : Type*} (F : Finset ι) (s : Finset ℕ) (u : ι → ℕ → ℕ → ℂ) :
    ((∑ χ ∈ F, ‖∑ h ∈ s, ∑ i ∈ s, u χ h i‖^2 : ℝ) : ℂ) =
      ∑ h ∈ s, ∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s, ∑ χ ∈ F, conj (u χ h i) * u χ k j := by
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj']
  conv_lhs =>
    arg 2; ext χ
    rw [mul_comm]
  simp only [map_sum,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm,sum_comm (s := s) (t := s) (f := fun k i =>
    ∑ j ∈ s, ∑ χ ∈ F, conj (u χ h i) * u χ k j)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def term (a m h i : ℕ) (f : ℕ → ℂ) (χ : DC q) :=
  if i+h ≤ m then f (i+h) * χ (a+i+h) * conj (f i * χ (a+i)) else 0

theorem term_sum (hf : ∀ i ∈ Ioc 0 m, ‖f i‖ ≤ 1) (a h k : ℕ)
    (hi : i ∈ Ioc 0 m) (hj : j ∈ Ioc 0 m) :
    ‖∑ χ : DC q, conj (term a m h i f χ) * term a m k j f χ‖ ≤
      if (h : ZMod q) * (a + j) = k * (a + i) then (q:ℝ) else 0 := by
  by_cases hh : i+h ≤ m
  swap
  · simp only [term,ite_eq_right hh,_root_.map_zero,zero_mul,sum_const_zero,norm_zero]
    split_ifs <;> positivity
  by_cases hk : j+k ≤ m
  swap
  · simp only [term,ite_eq_right hk,mul_zero,sum_const_zero,norm_zero]
    split_ifs <;> positivity
  let z := conj (f (i+h)) * f i * f (j+k) * conj (f j)
  let x : ZMod q := (a+i+h) * (a+j)
  let y : ZMod q := (a+j+k) * (a+i)
  have he : ∑ χ : DC q, conj (term a m h i f χ) * term a m k j f χ =
      z * gram univ x y := by
    rw [gram,mul_sum]
    refine sum_congr rfl fun χ _ => ?_
    simp only [term,ite_eq_left hh,ite_eq_left hk,map_mul,Complex.conj_conj,x,y,z]
    ring
  have hz : ‖z‖ ≤ 1 := by
    simp only [z,norm_mul,Complex.norm_conj]
    have hi' := hf _ (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1.trans_le (Nat.le_add_right _ _),hh⟩)
    have hj' := hf _ (mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1.trans_le (Nat.le_add_right _ _),hk⟩)
    calc
      _ ≤ 1 * 1 * 1 * (1:ℝ) := by gcongr <;> first | exact hf i hi | exact hf j hj
      _ = 1 := by norm_num
  have hc : x = y ↔ (h : ZMod q) * (a + j) = k * (a + i) := by
    unfold x y
    rw [add_mul,add_mul (a+(j:ZMod q)) (k:ZMod q),mul_comm (a+(i:ZMod q)),add_right_inj]
  simp only [he,norm_mul,← hc]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (all_bound _ _)


theorem sum_side (hb : Bounds X K) (hm : m^2 ≤ q) (hx : (m:ℝ) ≤ X)
    (hf : ∀ i ∈ Ioc 0 m, ‖f i‖ ≤ 1) (a : ℕ) :
    ∑ χ : DC q, ‖side m (fun i => f i * χ (a+i))‖^2 ≤ 4*K^2*m^2*q := by
  let u := fun (χ : DC q) h i => term a m h i f χ
  have he (χ : DC q) : side m (fun i => f i * χ (a+i)) =
      ∑ h ∈ Ioc 0 m, ∑ i ∈ Ioc 0 m, u χ h i := by
    simp only [u,term,side,Nat.cast_add,add_assoc]
  simp_rw [he]
  have hr := congrArg norm (switch_square univ (Ioc 0 m) u)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at hr
  rw [hr]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (congr_total hb hm hx a) (Nat.cast_nonneg q))
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun h _ => ?_
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun k _ => ?_
  let p (x : ℕ × ℕ) := (h:ZMod q)*(a+x.2) = k*(a+x.1)
  have hc : ((congrPairs q a m h k).card : ℝ) * q =
      ∑ i ∈ Ioc 0 m, ∑ j ∈ Ioc 0 m, if p (i,j) then (q:ℝ) else 0 := by
    rw [← nsmul_eq_mul,← sum_const]
    unfold congrPairs
    rw [sum_filter,sum_product]
  rw [hc]
  exact norm_sum_le_of_le _ fun _ hi => norm_sum_le_of_le _ fun _ hj => term_sum hf a h k hi hj

/-- Bounded coefficients on any translate of the first m integers, provided m² ≤ q.
The bound is over all primitive characters, including the trivial case q = 1. -/
theorem short_fourth (hb : Bounds X K) (hm : m^2 ≤ q) (hx : (m:ℝ) ≤ X)
    (hf : ∀ i ∈ Ioc 0 m, ‖f i‖ ≤ 1) (a : ℕ) :
    ∑ χ ∈ primitive q, ‖∑ i ∈ Ioc 0 m, f i * χ (a+i)‖^4 ≤ 34*K^2*q*m^2 := by
  have hc : ((primitive q).card : ℝ) ≤ q :=
    Nat.cast_le.mpr ((card_le_totient _).trans (Nat.totient_le _))
  have hk := hb.pos
  have h (χ : DC q) (i : ℕ) (hi : i ∈ Ioc 0 m) : ‖f i * χ (a+i)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf i hi)).trans (χ.norm_le_one _)
  refine (sum_le_sum (s := primitive q) (fun χ _ => fourth_side (h χ))).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have he := (sum_le_sum_of_subset_of_nonneg (subset_univ (primitive q))
    (fun _ _ _ => sq_nonneg _)).trans (sum_side hb hm hx hf a)
  refine (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8))).trans ?_
  nlinarith only [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (n := 2) hb.one))
    (show (0:ℝ) ≤ q*m^2 by positivity)]

end Sift

end
end PrimeVariance
