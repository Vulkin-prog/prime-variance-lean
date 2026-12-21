module

public import PrimeVariance.ShortFibre
public import PrimeVariance.DirectHybrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The hybrid estimate paired with a shifted character sum -/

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

theorem short_prefix [NeZero a] [NeZero e] (hx : 2 ≤ X)
    (hp : PartitionBounds (fifth X) (X^32) K) (hs : Band s S a e) (hu : S^2*e ≤ X^8)
    (hz : 1 ≤ Z) (hzx : Z ≤ X) (hj : j ∈ interval X Z) :
    ∑ i ∈ s, ∑ χ ∈ primitive (i*a), ‖twist (Ioc ⌊X⌋₊ j) Λ χ‖ ≤
      K^180 * hybridTarget X Z (S^2*e) := by
  obtain ⟨hl,hh⟩ := mem_Ioc.mp hj
  have hh' : Prefix X Z j :=
    ⟨hz,hzx,hl,(Nat.cast_le.mpr hh).trans (Nat.floor_le (by linarith))⟩
  have ht := (data_of_band hx hp hs hu).prefix_prime hh'
  rw [firstSum,Fintype.sum_sigma] at ht
  rw [← sum_coe_sort s]
  refine le_trans (le_of_eq ?_) (ht.trans ?_)
  · exact sum_congr rfl fun i _ => by rw [← sum_coe_sort (primitive (i.val*a))]; rfl
  have hx' : 0 < X := by linarith
  have hz' := zero_le_one.trans hz
  have hk := hp.budget.pos
  refine (mul_le_mul_of_nonneg_left (interval_comparison hx' hz' (by positivity))
    (by positivity : 0 ≤ K^179)).trans ?_
  rw [mul_left_comm]
  exact hp.budget.inflate_mul (by norm_num) (by decide)
    (hybrid_nonneg hx'.le hz' (by positivity))

theorem point_shift [NeZero q] (ha : Allowance T A K) (hp : χ.IsPrimitive) (hq : q ≠ 1)
    (he : S*E ≤ T^2) (hu : (q:ℝ) ≤ 2*(S*E)) (hH : 0 < H)
    (ha' : 0 ≤ A) (hx : 0 ≤ x) (hw : GridVariation W (A*x)) :
    ‖Ksum W H χ‖ ≤ x * pointBound K S E := by
  have hk := ha.large
  refine (translated_prefix hp hq hw hH).trans ?_
  apply (mul_le_mul_of_nonneg_left (ha.conductor_price he hu) (by positivity : 0 ≤ 2*(A*x))).trans
  rw [pointBound,show 2*(A*x)*(8*K*√(S*E)) = x*((16*A*K)*√(S*E)) by ring,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha.fixed (by linarith)) (Real.sqrt_nonneg _)) hx

def shortPair (s : Finset ℕ) (a j : ℕ) (W : 𝓢(ℝ,ℂ)) (H X : ℝ) :=
  ∑ i ∈ s, ∑ χ ∈ primitive (i*a),
    ‖twist (Ioc ⌊X⌋₊ j) Λ χ‖ * ‖Ksum W H χ‖

theorem short_pair [NeZero a] [NeZero e] (hx : 2 ≤ X)
    (hp : PartitionBounds (fifth X) (X^32) K) (hs : Band s S a e) (hu : S^2*e ≤ X^8)
    (hz : 1 ≤ Z) (hzx : Z ≤ X) (hj : j ∈ interval X Z) (ha : Allowance T A K)
    (he : S*(e:ℝ) ≤ T^2) (hH : 0 < H) (ha' : 0 ≤ A) (hx' : 0 ≤ x)
    (hw : GridVariation W (A*x)) :
    shortPair s a j W H X ≤
      K^180 * hybridTarget X Z (S^2*e) * (x * pointBound K S e) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (short_prefix hx hp hs hu hz hzx hj)
    (by unfold pointBound; positivity : 0 ≤ x*pointBound K S e))
  unfold shortPair
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have : NeZero i := hs.pos ⟨i,hi⟩
  have hu' : ((i*a:ℕ):ℝ) ≤ 2*(S*e) := by
    rw [Nat.cast_mul,← mul_assoc]
    exact mul_le_mul (hs.bounds _ hi).2 hs.ae (by positivity) (by linarith [hs.lower])
  rw [sum_mul]
  exact sum_le_sum fun χ hχ => mul_le_mul_of_nonneg_left
    (point_shift ha ((mem_primitive _).mp hχ) (hs.conductor i hi) he hu' hH ha' hx' hw)
    (norm_nonneg _)

theorem short_lift [NeZero e] [NeZero a] (hs : Band s S a e)
    (hw : Compact W) (hH : 0 < H) (ht : Squarefree t₁) (hT : Bounds T K) (heT : (e:ℝ) ≤ T)
    (hb : ∀ i ∈ s, ‖prefactor u₀ i t₁ b‖ ≤ C) :
    ∑ i ∈ s, shortRow r e u₀ t₁ a j b W H X i ≤
      liftDivisors (e*t₁) C (K/e) (fun l => shortPair s a j W (H/l) X) := by
  unfold shortPair
  rw [← lift_sum]
  refine sum_le_sum fun i hi => ?_
  have : NeZero i := hs.pos ⟨i,hi⟩
  rw [← lift_sum]
  refine sum_le_sum fun χ _ => ?_
  rw [← Vaughan.lift_mul]
  exact mul_le_mul_of_nonneg_left
    (cellWeight_le hw hH (hs.conductor i hi) (NeZero.pos e) ht hT heT (hb i hi) χ) (norm_nonneg _)

end Height


end
end PrimeVariance
