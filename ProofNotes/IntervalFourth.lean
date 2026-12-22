module

public import ProofNotes.IntervalProducts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A fourth moment for both signs of a short translated sum -/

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
open Smooth Paired Exc Translate
variable {χ : DC q} {t₁ o N₀ s₀ l₀ v₀ p₀ : ℕ} {k₀ : ℤ} {φ ψ : ℝ → ℂ}
variable {η ξ ρ α β γ : ℝ}

theorem sample_fourth (hs : LocalSieve F ω D) (hb : Budget B K)
    (hc : Compact W) (hw : GridVariation W A) (hl : Concentrated W u)
    (h₀ : 0 ≤ u) (hH : 0 < H) (hy : 1 ≤ Y) (hu : H*u ≤ Y) (hB : (4*H)^2 ≤ B) :
    ∑ i ∈ F, ‖positive W H (ω i)‖^4 ≤
      K^2*(D+H^2*u)*(5*Y*A^2)^2 := by
  let z := sampled W H
  let s := (initial (4*H)).filter fun i => z i ≠ 0
  have he (r : ι) : positive W H (ω r) = poly s z (ω r) := by
    rw [sample_poly hc hH]
    symm
    exact sum_subset (filter_subset _ _) fun i hi hi' => by
      have hh : z i = 0 := by
        by_contra ht
        exact hi' (mem_filter.mpr ⟨hi,ht⟩)
      change z i * _ = 0
      rw [hh,zero_mul]
  have hk := hb.pos
  have hd := zero_lt_one.trans_le hs.one
  have ht : Within s (4*H) :=
    fun i hi => within_initial _ i (mem_filter.mp hi).1
  have hv (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) : (i:ℝ)-j ≤ 4*u*H := by
    have hh := hl _ _ (show W (i/H) ≠ 0 from (mem_filter.mp hi).2)
      (show W (j/H) ≠ 0 from (mem_filter.mp hj).2)
    rw [← sub_div] at hh
    exact (div_le_iff₀ hH).mp hh
  have hm : mass s z ≤ 5*Y*A^2 := le_trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    (short_mass hc hw hl hH hy hu)
  simp_rw [he]
  refine (local_fourth hs hb ht h₀ hH.le hv hB z).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mass_nonneg _ _) hm 2) (by positivity)

theorem signs_cost (z w : ℂ) : ‖z+w‖^4 ≤ 8*(‖z‖^4+‖w‖^4) := by
  have hh : ‖z+w‖^2 ≤ 2*(‖z‖^2+‖w‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans
      (by nlinarith [sq_nonneg (‖z‖-‖w‖)])
  refine (le_of_eq (by ring) : ‖z+w‖^4 ≤ (‖z+w‖^2)^2).trans ?_
  refine (pow_le_pow_left₀ (sq_nonneg _) hh 2).trans ?_
  nlinarith [sq_nonneg (‖z‖^2-‖w‖^2)]

theorem signed_fourth {m : ι → ℕ} [∀ i, NeZero (m i)] (χ : ∀ i, DC (m i))
    (hm : ∀ i ∈ F, m i ≠ 1) (hs : LocalSieve F (fun i n => χ i n) D) (hb : Budget B K)
    (hc : Compact W) (hw : GridVariation W A) (hl : Concentrated W u)
    (h₀ : 0 ≤ u) (hH : 0 < H) (hy : 1 ≤ Y) (hu : H*u ≤ Y) (hB : (4*H)^2 ≤ B) :
    ∑ i ∈ F, ‖Ksum W H (χ i)‖^4 ≤
      16*(K^2*(D+H^2*u)*(5*Y*A^2)^2) := by
  have h₁ := sample_fourth hs hb (compact_conj hc) hw.conjugate hl.conj h₀ hH hy hu hB
  have h₂ := sample_fourth hs hb (compact_reflected (compact_conj hc))
    hw.conjugate.neg_arg hl.conj.reflected h₀ hH hy hu hB
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring))
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [short_eq,twisted_split_sign _ hH _ (hm i hi)]
  exact (signs_cost _ _).trans_eq (by rw [norm_mul,DirichletCharacter.norm_neg_one,one_mul])

theorem price_shift (hb : Budget B K) (hS : 1 ≤ S) (he : E ≤ Δ) (hd : 1 ≤ Δ)
    (hy : 1 ≤ Y) (ha : 0 ≤ A) (ha' : A ≤ K) (hx : 0 ≤ x)
    (hv : H^2*u ≤ (S*Δ)^2) :
    16*(K^2*(S^2*E+H^2*u)*(5*(Y*Δ)*(A*x)^2)^2) ≤ K^12*x^4*S^2*Δ^4*Y^2 := by
  have hh := zero_lt_one.trans_le hS
  have hy' := zero_lt_one.trans_le hy
  have hd' := zero_lt_one.trans_le hd
  have hk := hb.pos
  have hu : E ≤ Δ^2 := he.trans (le_self_pow₀ hd (by decide))
  have hf : 800 ≤ K^6 := (by norm_num : (800:ℝ) ≤ 4096^6).trans
    (pow_le_pow_left₀ (by norm_num) hb.large 6)
  calc
    _ ≤ 16*(K^2*(S^2*Δ^2+(S*Δ)^2)*(5*(Y*Δ)*(K*x)^2)^2) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (sq_nonneg _) (by positivity))
        (by norm_num)
      · gcongr
      · gcongr
    _ = 800 * (K^6*x^4*S^2*Δ^4*Y^2) := by ring
    _ ≤ K^6 * (K^6*x^4*S^2*Δ^4*Y^2) := by gcongr
    _ = _ := by ring

/-- Here Y is the interval length divided by q. -/
theorem weight_moment [NeZero a] [NeZero e] (hs : Band s S a e) (hb : Budget B K)
    (he : (e:ℝ) ≤ Δ) (hd : 1 ≤ Δ) (hy : 1 ≤ Y)
    (ha : 0 ≤ A) (ha' : A ≤ K) (hx : 0 ≤ x)
    (hc : Compact W) (hw : GridVariation W (A*x)) (hl : Concentrated W u)
    (h₀ : 0 ≤ u) (hH : 0 < H) (hu : H*u ≤ Y*Δ) (hv : H^2*u ≤ (S*Δ)^2) (hB : (4*H)^2 ≤ B) :
    ∑ i : rows s a, strain s a W H i ^ 4 ≤ K^12*x^4*S^2*Δ^4*Y^2 := by
  have : ∀ i : ↥s, NeZero i.val := hs.pos
  let m := fun u : rows s a => u.1.val*a
  have : ∀ u, NeZero (m u) := fun u => inferInstanceAs (NeZero (u.1.val*a))
  have hm (r : rows s a) (_ : r ∈ (univ : Finset (rows s a))) : m r ≠ 1 :=
    hs.conductor _ r.1.property
  exact (signed_fourth (m:=m) (fun u => u.2.val) hm (band_family hs hb).sieve hb hc hw hl h₀ hH
    (one_le_mul_of_one_le_of_one_le hy hd) hu hB).trans
    (price_shift hb hs.lower he hd hy ha ha' hx hv)

end
end PrimeVariance.IntervalPair
