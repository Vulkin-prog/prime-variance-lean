module

public import PrimeVariance.BandSavings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One conductor band on a short interval -/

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
variable {l₀ v₀ p₀ u₀ s₀ N₀ t₁ : ℕ} {k₀ : ℤ} {U₀ : Finset ℤ}

open Exc Translate

structure Strip (X Z Y K R P₀ P A Δ : ℝ) (r : ℕ) (I : Finset ℕ)
    (b f : ℕ → ℂ) (Φ : 𝓢(ℝ,ℂ)) : Prop where
  control : Bounds (2*X) K
  allowance : Allowance (2*X) A K
  parts : PartitionBounds (fifth X) (X^32) K
  height : 2 ≤ X
  length : 1 ≤ Z
  top : Z ≤ X
  unit : 1 ≤ R
  shift : 1 ≤ Y
  gap : Y*R^16 ≤ P₀
  ppos : 0 ≤ P
  upper : P ≤ 2*X
  room : P*R^16 ≤ Z / shortThreshold X Z
  support : Support I b P₀ P K
  divisor : 1 ≤ Δ
  area : Z/r = Y*Δ
  rpos : 0 < r
  rle : (r:ℝ) ≤ Z
  smooth : ∀ m, ‖translate Φ X Z m‖ ≤ K
  cutoff : Cutoff Φ 1
  variation : VariationData Φ A
  samples : Samples ⌊X⌋₊ ⌊X+Z⌋₊ f K
  mass : (∑ n ∈ interval X Z, ‖mangoldtWeight f n‖) ≤ 3*Z*K^2

namespace Strip
variable (h : Strip X Z Y K R P₀ P A Δ r I b f Φ)
    (bl : Block (2*X) K P₀ P r e u₀ a (stripSet c X Z r) (translate Φ X Z) I b)
include h bl

omit bl in
theorem xpos : 0 < X := by linarith [h.height]
omit bl in
theorem zpos : 0 < Z := zero_lt_one.trans_le h.length
omit bl in
theorem hpos : 0 < X/r := div_pos h.xpos (by exact_mod_cast h.rpos)
omit bl in
theorem Rpos : 0 < R := zero_lt_one.trans_le h.unit
omit bl in
theorem ypos : 0 < Y := zero_lt_one.trans_le h.shift
omit bl in
theorem dpos : 0 < Δ := zero_lt_one.trans_le h.divisor
omit bl in
theorem p₀pos : 0 < P₀ := lt_of_lt_of_le (mul_pos h.ypos (pow_pos h.Rpos 16)) h.gap

omit bl in
theorem range (c : Sign) : ShiftRange (2*X) r (stripSet c X Z r) :=
  ⟨h.rpos,fun hh => (mem_filter.mp hh).2.1 rfl,fun _ hin => (mem_filter.mp hin).2.2⟩

omit bl in
theorem capacity (hs : 1 ≤ S) (hu : S ≤ P) (he : (e:ℝ) ≤ 2*X) : S^2*e ≤ X^8 := by
  have hx := h.height
  have hs' := hu.trans h.upper
  calc
    _ ≤ (2*X)^2*(2*X) := by gcongr
    _ ≤ (X*X)^2*(X*X) := by gcongr
    _ = X^6 := by ring
    _ ≤ X^8 := pow_le_pow_right₀ (by linarith) (by decide)

theorem per_edge (hd : (e:ℝ) ≤ Δ) (hs : Band s S a e) (hu : S ≤ P)
    (ht : t₁ ∈ initial P) (ht' : Squarefree t₁) (hi : ∀ i ∈ s, u₀*(i*t₁) ∈ I)
    (hl : R^2 ≤ S ∨ R^8 ≤ Δ) (hj : j ∈ interval X Z)
    (hx : 0 ≤ x) (hw : GridVariation W (A*x)) (hc : Compact W) :
    ∑ i ∈ s, shortRow r e u₀ t₁ a j b W (X/r) X i ≤ x * (1/t₁) * (3*K^187*Z*Δ/R) := by
  have he := bl.epos
  have ha := bl.apos
  have hK := h.control.pos
  have hS := zero_lt_one.trans_le hs.lower
  have hx' := h.xpos
  have : NeZero e := ⟨he.ne'⟩
  have : NeZero a := ⟨ha.ne'⟩
  obtain ⟨ht₀,htP⟩ := within_initial _ _ ht
  have hst := hu.trans h.upper
  have htt := htP.trans h.upper
  have hte := bl.ele
  have hse : S*(e:ℝ) ≤ (2*X)^2 := by rw [sq]; gcongr
  have het : ((e*t₁:ℕ):ℝ) ≤ (2*X)^2 := by rw [Nat.cast_mul,sq]; gcongr
  have hb (i : ℕ) (hi' : i ∈ s) : ‖prefactor u₀ i t₁ b‖ ≤ K^2/(S*t₁) := by
    refine (coefficient h.control h.support h.upper (hi _ hi')).trans ?_
    have := (hs.bounds _ hi').1
    gcongr
  refine (short_lift hs hc h.hpos ht' h.control hte hb).trans ?_
  have hnn := hybrid_nonneg h.xpos.le h.zpos.le (by positivity : 0 ≤ S^2*e)
  refine (lift_le h.control (Nat.mul_pos he ht₀) het (by positivity) (by positivity)
    (show 0 ≤ K^180*hybridTarget X Z (S^2*e)*(x*pointBound K S e) by
      unfold pointBound; positivity) (fun l hl' => ?_)).trans ?_
  · exact short_pair h.height h.parts hs (h.capacity hs.lower hu hte) h.length h.top hj
      h.allowance hse (div_pos h.hpos (by positivity)) h.variation.nn hx hw
  · exact short_price h.xpos h.zpos h.unit hs.lower (by exact_mod_cast he) hd
      ((mul_le_mul_of_nonneg_right hu (by have := h.Rpos; positivity)).trans h.room)
      hl hK (by positivity) hx

end Strip

end Height


end
end PrimeVariance
