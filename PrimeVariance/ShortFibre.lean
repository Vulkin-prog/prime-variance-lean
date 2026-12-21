module

public import PrimeVariance.ShortEdges
public import PrimeVariance.FibreSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separation on the displaced interval -/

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

def stripSet (c : Sign) (X Z : ℝ) (r : ℕ) :=
  shortWindow (offset c X Z) Z (2*X) r

theorem strip_covers (hz : 1 ≤ Z) (hzx : Z ≤ X) (hr : 0 < r) (hΦ : Cutoff Φ 1)
    (hn : n ∈ interval X Z) :
    Covers (stripSet c X Z r) (orient c n) r (translate Φ X Z) :=
  (short_grid hz hzx).covers hΦ (by rwa [one_mul]) c hr

theorem box_covers_short (hz : 1 ≤ Z) (hzx : Z ≤ X) (hr : 0 < r) (hΦ : Cutoff Φ 1)
    (hn : n ∈ interval X Z) :
    Covers (shiftsBox (4*(X/r))) (orient c n) r (translate Φ X Z) := by
  intro k hk hw
  have hx := (zero_lt_one.trans_le hz).trans_le hzx
  obtain ⟨hl,hu⟩ := (short_grid hz hzx).loc hΦ hw
  have hn' := ((short_grid hz hzx).within n (by rwa [one_mul])).2
  rw [box_mem (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (r:ℝ))]
  refine ⟨hk,?_⟩
  rw [← Int.cast_natCast (R := ℝ),Int.natCast_natAbs,Int.cast_abs,
    ← Nat.abs_cast (R := ℝ) r,← abs_mul,abs_le]
  cases c <;> simp only [orient,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    Int.cast_neg] at hl hu <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]

theorem replace_strip (hz : 1 ≤ Z) (hzx : Z ≤ X) (hr : 0 < r) (hΦ : Cutoff Φ 1) :
    term r e u₀ a (stripSet c X Z r) c (interval X Z) (mangoldtWeight f)
        (translate Φ X Z) b i t₁ =
      term r e u₀ a (shiftsBox (4*(X/r))) c (interval X Z) (mangoldtWeight f)
        (translate Φ X Z) b i t₁ := by
  unfold term cells
  congr 1
  refine sum_congr rfl fun n hn => congrArg (mangoldtWeight f n * ·) ?_
  have hx := (zero_lt_one.trans_le hz).trans_le hzx
  let V := stripSet c X Z r ∩ shiftsBox (4*(X/r))
  refine (sum_subset (show V ⊆ stripSet c X Z r from inter_subset_left) ?_).symm.trans
    (sum_subset (show V ⊆ shiftsBox (4*(X/r)) from inter_subset_right) ?_)
  · intro k hk hkn
    have hh := (mem_filter.mp hk).2.1
    have he : translate Φ X Z (orient c n+k*r) = 0 := by
      by_contra ht
      exact hkn (mem_inter.mpr ⟨hk,box_covers_short hz hzx hr hΦ hn k hh ht⟩)
    rw [he,zero_mul]
  · intro k hk hkn
    have hh := ((box_mem (by positivity)).mp hk).1
    have he : translate Φ X Z (orient c n+k*r) = 0 := by
      by_contra ht
      exact hkn (mem_inter.mpr ⟨strip_covers hz hzx hr hΦ hn k hh ht,hk⟩)
    rw [he,zero_mul]

def shortRow (r e u t a j : ℕ) (b : ℕ → ℂ) (W : 𝓢(ℝ,ℂ)) (H X : ℝ) (i : ℕ) :=
  ∑ χ ∈ primitive (i*a), ‖twist (Ioc ⌊X⌋₊ j) Λ χ‖ * ‖cellWeight r e u i t b W H χ‖

def shortAmount (r e u a : ℕ) (X Z : ℝ) (f b : ℕ → ℂ) (Φ : 𝓢(ℝ,ℂ)) (c : Sign) :=
  term r e u a (stripSet c X Z r) c (interval X Z) (mangoldtWeight f) (translate Φ X Z) b

theorem short_cost [NeZero (i*a)] (hz : 1 ≤ Z) (hzx : Z ≤ X) (hr : 0 < r)
    (hΦ : Cutoff Φ 1) :
    ‖shortAmount r e u₀ a X Z f b Φ c i t₁‖ ≤
      ∑ j ∈ interval X Z, shortRow r e u₀ t₁ a j b (edge ⌊X+Z⌋₊
        (line c f (squeezed Φ ((zero_lt_one.trans_le hz).trans_le hzx)
          (zero_lt_one.trans_le hz)) X) j) (X/r) X i := by
  have hz' := zero_lt_one.trans_le hz
  have hx := hz'.trans_le hzx
  rw [shortAmount,replace_strip hz hzx hr hΦ,
    term_eq (z := fun j k => edge ⌊X+Z⌋₊ (line c f (squeezed Φ hx hz') X) j (k / (X/r)))
      (fun _ hn k _ => short_edge_identity hx hz' hn k)]
  unfold shortRow
  rw [sum_comm (s := interval X Z)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (phase_le χ)).trans
    ((norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_))
  have hj' := (mem_Ioc.mp hj).2
  rw [norm_mul,show (interval X Z).filter (fun n => n ≤ j) = Ioc ⌊X⌋₊ j by
    ext; simp [interval]; omega]
  exact le_rfl

end Height


end
end PrimeVariance
