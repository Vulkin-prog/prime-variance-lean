module

public import PrimeVariance.PoleProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An assignment bound for colliding frequencies -/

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

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_swap_eq {f : ι → ι → ℝ} (σ : Equiv.Perm ι) (i j : ι) (h : i ≠ j) :
    (∑ a, f a (σ (Equiv.swap i j a))) + (f i (σ i) + f j (σ j)) =
      (∑ a, f a (σ a)) + (f i (σ j) + f j (σ i)) := by
  have he (g : ι → ℝ) : ∑ a, g a = (g i + g j) + ∑ a ∈ (univ.erase i).erase j, g a := by
    rw [add_assoc,add_sum_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
      add_sum_erase _ _ (mem_univ _)]
  rw [he,he (fun a => f a (σ a)),Equiv.swap_apply_left,Equiv.swap_apply_right]
  have hs : ∑ a ∈ (univ.erase i).erase j, f a (σ (Equiv.swap i j a)) =
      ∑ a ∈ (univ.erase i).erase j, f a (σ a) := by
    apply sum_congr rfl
    intro a ha
    obtain ⟨ha',ha''⟩ := mem_erase.mp ha
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp ha'').1 ha']
  rw [hs]
  ring

/-- Maximize the sum of reciprocal distances. A single transposition then
controls both cross distances for every pair of matched indices. -/
theorem assignment (D : ι → ι → ℝ) (hd : ∀ i j, 0 < D i j) :
    ∃ σ : Equiv.Perm ι, ∀ i j, min (D i (σ i)) (D j (σ j)) ≤ 2*D i (σ j) := by
  let f (i j : ι) := (D i j)⁻¹
  obtain ⟨σ,_,hσ⟩ := exists_max_image univ
    (fun σ : Equiv.Perm ι => ∑ i, f i (σ i)) univ_nonempty
  refine ⟨σ,fun i j => ?_⟩
  by_cases hh : i = j
  · subst j
    rw [min_self]
    linarith [hd i (σ i)]
  have he := hσ ((Equiv.swap i j).trans σ) (mem_univ _)
  simp only [Equiv.trans_apply] at he
  have hu : f i (σ j) ≤ f i (σ i)+f j (σ j) := by
    have := inv_pos.mpr (hd j (σ i))
    change 0 < f j (σ i) at this
    linarith only [this,he,sum_swap_eq (f := f) σ i j hh]
  let m := min (D i (σ i)) (D j (σ j))
  have hm : 0 < m := lt_min (hd _ _) (hd _ _)
  have hc : (D i (σ j))⁻¹ ≤ 2*m⁻¹ := by
    rw [two_mul]
    exact hu.trans (add_le_add (inv_anti₀ hm (min_le_left _ _)) (inv_anti₀ hm (min_le_right _ _)))
  rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (hd _ _) hm,one_mul] at hc
  exact hc

def bracket (h x y : ℝ) := h+|x-y|

variable {h : ℝ}
theorem bracket_pos (hh : 0 < h) (x y : ℝ) : 0 < bracket h x y :=
  add_pos_of_pos_of_nonneg hh (abs_nonneg _)

theorem bracket_comm (h x y : ℝ) : bracket h x y = bracket h y x := by
  rw [bracket,bracket,abs_sub_comm]

theorem bracket_triangle (hh : 0 < h) (x y z : ℝ) :
    bracket h x z ≤ bracket h x y + bracket h y z := by
  unfold bracket
  linarith [abs_sub_le x y z]

theorem bracket_rectangle (hh : 0 < h) (x y u v : ℝ)
    (h₁ : min (bracket h x u) (bracket h y v) ≤ 2 * bracket h x v)
    (h₂ : min (bracket h x u) (bracket h y v) ≤ 2 * bracket h y u) :
    bracket h x y * bracket h u v ≤ 9 * (bracket h x v * bracket h y u) := by
  have hb := bracket_pos hh
  rcases le_total (bracket h x u) (bracket h y v) with e | e
  · rw [min_eq_left e] at h₁ h₂
    have hx : bracket h x y ≤ 3 * bracket h y u := by
      linarith only [h₂,bracket_triangle hh x u y,bracket_comm h u y]
    have hy : bracket h u v ≤ 3 * bracket h x v := by
      linarith only [h₁,bracket_triangle hh u x v,bracket_comm h x u]
    exact (mul_le_mul hx hy (hb _ _).le (by have := hb y u; positivity)).trans_eq (by ring)
  · rw [min_eq_right e] at h₁ h₂
    have hx : bracket h x y ≤ 3 * bracket h x v := by
      linarith only [h₁,bracket_triangle hh x v y,bracket_comm h v y]
    have hy : bracket h u v ≤ 3 * bracket h y u := by
      linarith only [h₂,bracket_triangle hh u y v,bracket_comm h y u]
    exact (mul_le_mul hx hy (hb _ _).le (by have := hb x v; positivity)).trans_eq (by ring)


section Rectangle
variable {M : Type*} [CommMonoid M]

def rectProd (f : ι → ι → M) := ∏ i, ∏ j, f i j
def offProd (f : ι → ι → M) := ∏ i, ∏ j ∈ univ.erase i, f i j

theorem offProd_diag (f : ι → ι → M) :
    offProd f * ∏ i, f i i = rectProd f := by
  rw [offProd,rectProd,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => prod_erase_mul _ _ (mem_univ i)

omit [DecidableEq ι] in
theorem rectProd_swap (f : ι → ι → M) :
    rectProd (fun i j => f j i) = rectProd f := prod_comm

theorem offProd_ite (f : ι → ι → M) :
    offProd f = rectProd (fun i j => if i = j then 1 else f i j) := by
  rw [rectProd,offProd]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_erase_mul _ _ (mem_univ i),ite_eq_left rfl,mul_one]
  exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1.symm).symm

theorem offProd_swap (f : ι → ι → M) :
    offProd (fun i j => f j i) = offProd f := by
  rw [offProd_ite,offProd_ite,← rectProd_swap (fun i j => if i = j then 1 else f i j)]
  unfold rectProd
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  by_cases he : i = j
  · subst j; rfl
  · simp [he,Ne.symm he]

theorem offProd_perm (f : ι → ι → M) (σ : Equiv.Perm ι) :
    offProd (fun i j => f (σ i) (σ j)) = offProd f := by
  rw [offProd_ite,offProd_ite,rectProd,rectProd,← Equiv.prod_comp σ
    (fun i => ∏ j, if i = j then 1 else f i j)]
  apply prod_congr rfl
  intro i _
  rw [← Equiv.prod_comp σ (fun j => if σ i = j then 1 else f (σ i) j)]
  simp

omit [DecidableEq ι] in
theorem rectProd_right (f : ι → ι → M) (σ : Equiv.Perm ι) :
    rectProd (fun i j => f i (σ j)) = rectProd f := by
  apply prod_congr rfl
  intro i _
  exact Equiv.prod_comp σ (f i)

theorem offProd_mul (f g : ι → ι → M) :
    offProd (fun i j => f i j * g i j) = offProd f * offProd g := by
  simp only [offProd,prod_mul_distrib]

omit [DecidableEq ι] in
theorem rectProd_mul (f g : ι → ι → M) :
    rectProd (fun i j => f i j * g i j) = rectProd f * rectProd g := by
  simp only [rectProd,prod_mul_distrib]

end Rectangle
theorem offProd_le {f g : ι → ι → ℝ} (hf : ∀ i j, 0 ≤ f i j)
    (hl : ∀ i j, i ≠ j → f i j ≤ g i j) :
    offProd f ≤ offProd g :=
  prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => hf i j)
    fun i _ => prod_le_prod₀ (fun j _ => hf i j) fun j hj => hl i j (mem_erase.mp hj).1.symm

omit [DecidableEq ι] in
theorem rectProd_le {f g : ι → ι → ℝ} (hf : ∀ i j, 0 ≤ f i j) (hl : ∀ i j, f i j ≤ g i j) :
    rectProd f ≤ rectProd g :=
  prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => hf i j)
    fun i _ => prod_le_prod₀ (fun j _ => hf i j) fun j _ => hl i j

theorem offProd_pos {f : ι → ι → ℝ} (hf : ∀ i j, 0 < f i j) : 0 < offProd f :=
  prod_pos fun i _ => prod_pos fun j _ => hf i j

omit [DecidableEq ι] in
theorem rectProd_pos {f : ι → ι → ℝ} (hf : ∀ i j, 0 < f i j) : 0 < rectProd f :=
  prod_pos fun i _ => prod_pos fun j _ => hf i j

theorem matching (hh : 0 < h) (x y : ι → ℝ) :
    ∃ σ : Equiv.Perm ι, offProd (fun i j => bracket h (x i) (x j)) *
       offProd (fun i j => bracket h (y i) (y j)) *
       (∏ i, bracket h (x i) (y (σ i)))^2 ≤
       offProd (fun _ _ : ι => (9 : ℝ)) * (rectProd (fun i j => bracket h (x i) (y j)))^2 := by
  obtain ⟨σ,hσ⟩ := assignment (fun i j => bracket h (x i) (y j))
    (fun _ _ => bracket_pos hh _ _)
  let A (i j : ι) := bracket h (x i) (y (σ j))
  have hs : offProd (fun i j => bracket h (x i) (x j) * bracket h (y (σ i)) (y (σ j))) ≤
      offProd (fun i j => 9 * (A i j * A j i)) := by
    refine offProd_le (fun _ _ => mul_nonneg (bracket_pos hh _ _).le (bracket_pos hh _ _).le)
      (fun i j _ => bracket_rectangle hh _ _ _ _ (hσ i j) ?_)
    rw [min_comm]
    exact hσ j i
  rw [offProd_mul,offProd_perm (fun i j => bracket h (y i) (y j)) σ,offProd_mul,
    offProd_mul,offProd_swap A,← sq] at hs
  refine ⟨σ,(mul_le_mul_of_nonneg_right hs (sq_nonneg (∏ i, A i i))).trans_eq ?_⟩
  rw [mul_assoc,← mul_pow,offProd_diag,show rectProd A = _ from
    rectProd_right (fun i j => bracket h (x i) (y j)) σ]

def sep (H : ℝ) (v w : Freq) := bracket H⁻¹ v.2 w.2

def along (H : ℝ) (σ : Equiv.Perm (Fin k)) (V : Box k) :=
  ∏ i, (sep H (V.1 i) (V.2 (σ i)))⁻¹^2

def total (H : ℝ) (V : Box k) := ∑ σ, along H σ V

def mesh (H : ℝ) (X : Points k) := offProd (fun i j => sep H (X i) (X j))

def across (H : ℝ) (V : Box k) := rectProd (fun i j => sep H (V.1 i) (V.2 j))

theorem sep_pos (hh : 0 < H) (v w : Freq) : 0 < sep H v w := bracket_pos (by positivity) _ _

theorem along_pos (hh : 0 < H) (σ : Equiv.Perm (Fin k)) (V : Box k) :
    0 < along H σ V :=
  prod_pos fun _ _ => pow_pos (inv_pos.mpr (sep_pos hh _ _)) _

theorem total_pos (hh : 0 < H) (V : Box k) : 0 < total H V :=
  sum_pos (fun _ _ => along_pos hh _ _) univ_nonempty

theorem mesh_pos (hh : 0 < H) (X : Points k) : 0 < mesh H X :=
  offProd_pos fun _ _ => sep_pos hh _ _

theorem across_pos (hh : 0 < H) (V : Box k) : 0 < across H V :=
  rectProd_pos fun _ _ => sep_pos hh _ _

def matchConst (k : ℕ) := offProd (fun _ _ : Fin k => (9 : ℝ))

theorem matchConst_pos (k : ℕ) : 0 < matchConst k := offProd_pos (fun _ _ => by norm_num)

theorem matching_bound (hh : 0 < H) (V : Box k) :
    mesh H V.1 * mesh H V.2 / (across H V)^2 ≤ matchConst k * total H V := by
  obtain ⟨σ,he⟩ := matching (inv_pos.mpr hh) (fun i => (V.1 i).2) (fun i => (V.2 i).2)
  have hc : along H σ V ≤ total H V :=
    single_le_sum (fun τ _ => (along_pos hh τ V).le) (mem_univ σ)
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (matchConst_pos k).le)
  have ha := across_pos hh V
  have hb : 0 < ∏ i, sep H (V.1 i) (V.2 (σ i)) := prod_pos fun _ _ => sep_pos hh _ _
  rw [along,prod_pow,prod_inv_distrib,inv_pow,← div_eq_mul_inv,div_le_div_iff₀
    (by positivity) (by positivity)]
  exact he

end Gaussian

end
end PrimeVariance
