module

public import PrimeVariance.RectangleCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dyadic ranges for bilinear sums -/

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

def depth (X : ℝ) := Nat.log 2 ⌊X⌋₊ + 1

theorem depth_le (hx : 1 ≤ X) (hk : 4 ≤ K) (hl : Real.log X ≤ K) :
    (depth X:ℝ)+1 ≤ K^2 := by
  have hn : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (zero_le_one.trans hx)).mpr (by simpa using hx)
  have hp := Nat.pow_log_le_self 2 (show ⌊X⌋₊ ≠ 0 by omega)
  have he : (2:ℝ)^Nat.log 2 ⌊X⌋₊ ≤ X :=
    (show (2:ℝ)^Nat.log 2 ⌊X⌋₊ ≤ (⌊X⌋₊:ℝ) by exact_mod_cast hp).trans
      (Nat.floor_le (zero_le_one.trans hx))
  have hv := (Real.log_le_log (by positivity) he).trans hl
  rw [Real.log_pow] at hv
  have hh : (1:ℝ)/2 ≤ Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at this
    linarith
  have hg := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Nat.log 2 ⌊X⌋₊))
  unfold depth
  push_cast
  nlinarith

theorem depth_index (h : Within s X) (hn : n ∈ s) : Nat.log 2 n ∈ range (depth X) := by
  obtain ⟨hn₀,hnX⟩ := h n hn
  exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.log_mono_right
    ((Nat.le_floor_iff ((Nat.cast_nonneg n).trans hnX)).mpr hnX)))

theorem depth_max (h : Within s X) (hn : n ∈ s) : n < 2^depth X := by
  have hx := (h n hn).2
  exact ((Nat.le_floor_iff ((Nat.cast_nonneg n).trans hx)).mpr hx).trans_lt
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)

def dyad (s : Finset ℕ) (i : ℕ) := s.filter fun m => Nat.log 2 m = i

def InScale (s : Finset ℕ) (M : ℝ) :=
  ∀ n ∈ s, 0 < n ∧ M ≤ n ∧ (n:ℝ) ≤ 2*M

theorem InScale.within (h : InScale s M) : Within s (2*M) :=
  fun n hn => ⟨(h n hn).1,(h n hn).2.2⟩

theorem InScale.upper (h : InScale s M) (hu : Within s X) (hs : s.Nonempty) : M ≤ X := by
  obtain ⟨m,hm⟩ := hs
  exact (h m hm).2.1.trans (hu m hm).2

theorem dyad_within (hs : Within s X) (i : ℕ) : Within (dyad s i) X :=
  fun n hn => hs n (mem_filter.mp hn).1

theorem dyad_range (hs : Within s X) (i : ℕ) : InScale (dyad s i) (2^i) := by
  intro n hn
  obtain ⟨hm,rfl⟩ := mem_filter.mp hn
  have hp := (hs n hm).1
  refine ⟨hp,by exact_mod_cast Nat.pow_log_le_self 2 hp.ne',?_⟩
  have hu := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  rw [pow_succ'] at hu
  exact_mod_cast hu

theorem total_dyad (hw : ∀ i ∈ F, 0 ≤ w i) (hs : Within s X) (hK : (depth X:ℝ) ≤ K)
    (J : ℕ → ι → ℂ) (h : ∀ i ∈ range (depth X),
      total F w (fun r => ∑ n ∈ dyad s i, J n r) ≤ C) (hc : 0 ≤ C) :
    total F w (fun r => ∑ n ∈ s, J n r) ≤ K*C := by
  have he (r : ι) : ∑ n ∈ s, J n r =
      ∑ i ∈ range (depth X), ∑ n ∈ dyad s i, J n r :=
    (sum_fiberwise_of_maps_to (fun n hn => depth_index hs hn) _).symm
  simp_rw [he]
  refine (total_triangle hw _ _).trans ((sum_le_sum h).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hK hc


theorem total_dyad₂ (hw : ∀ i ∈ F, 0 ≤ w i) (hs : Within s X) (ht : Within t X)
    (hK : (depth X:ℝ) ≤ K) (J : ι → ℕ → ℕ → ℂ)
    (h : ∀ i ∈ range (depth X), ∀ l ∈ range (depth X),
      total F w (boxSum (dyad s i) (dyad t l) J) ≤ C) (hc : 0 ≤ C) :
    total F w (boxSum s t J) ≤ K^2*C := by
  have hk := (Nat.cast_nonneg _).trans hK
  rw [sq,mul_assoc]
  refine total_dyad hw hs hK (fun m r => ∑ n ∈ t, J r m n) ?_ (mul_nonneg hk hc)
  intro i hi
  rw [show (fun r => ∑ m ∈ dyad s i, ∑ n ∈ t, J r m n) =
    (fun r => ∑ n ∈ t, ∑ m ∈ dyad s i, J r m n) from funext fun _ => sum_comm]
  refine total_dyad hw ht hK (fun n r => ∑ m ∈ dyad s i, J r m n) ?_ hc
  intro l hl
  exact le_trans (le_of_eq (congrArg (total F w) (funext fun _ => sum_comm))) (h i hi l hl)

def hyperbola (j : ℕ) (J : ι → ℕ → ℕ → ℂ) (i : ι) (m n : ℕ) : ℂ :=
  if m*n ≤ j then J i m n else 0

theorem hyperbola_cut (hs : Within s X) (ht : Within t X)
    (h : rectangle F w s t J C) (hw : ∀ i ∈ F, 0 ≤ w i) (hc : 0 ≤ C)
    (hK : (depth X:ℝ)+1 ≤ K) (j : ℕ) :
    total F w (boxSum s t (hyperbola j J)) ≤ K*(C*√(s.card)*√(t.card)) := by
  have he : boxSum s t (hyperbola j J) = prefixSum s t (fun m => j/m) J := by
    ext1 i
    refine sum_congr rfl fun m hm => ?_
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp only [hyperbola,Nat.le_div_iff_mul_le (hs _ hm).1,mul_comm m]
  rw [he]
  refine (h.cut hw hc _ (depth X) 0 (fun n hn => ⟨Nat.zero_le _,?_⟩)).trans
    (mul_le_mul_of_nonneg_right hK (by positivity))
  rw [zero_add]
  exact depth_max ht hn

theorem big_product (hs : InScale s M) (ht : InScale t N) (hm : 0 ≤ M)
    (hj : (j:ℝ) ≤ X) (h : X < M*N) (F : Finset ι) (w : ι → ℝ)
    (J : ι → ℕ → ℕ → ℂ) :
    total F w (boxSum s t (hyperbola j J)) = 0 := by
  have he (m : ℕ) (h₁ : m ∈ s) (n : ℕ) (h₂ : n ∈ t) : ¬m*n ≤ j := by
    have hc := mul_le_mul (ht n h₂).2.1 (hs m h₁).2.1 hm (Nat.cast_nonneg _)
    rw [mul_comm (n:ℝ),mul_comm N,← Nat.cast_mul] at hc
    exact not_le.mpr (Nat.cast_lt.mp (hj.trans_lt (h.trans_le hc)))
  unfold total boxSum
  refine sum_eq_zero fun i _ => ?_
  have hz : (∑ m ∈ s, ∑ n ∈ t, hyperbola j J i m n) = 0 :=
    sum_eq_zero fun m hm => sum_eq_zero fun n hn => ite_eq_right (he m hm n hn)
  rw [hz,norm_zero,mul_zero]

end Vaughan

end
end PrimeVariance
