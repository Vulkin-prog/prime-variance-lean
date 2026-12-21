module

public import PrimeVariance.ProfileEdges
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gcd classes of signed shifts as dilated short sums -/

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


open Translate

theorem box_multiples (hw : Compact W) (hH : 0 < H) (hq : q ≠ 1)
    (hd : 0 < d) (χ : DC q) :
    ∑ k ∈ shiftsBox (4*H) with d ∣ k.natAbs, W (k/H) * conj (χ k) =
      conj (χ d) * Ksum W (H/d) χ := by
  let f (k : ℤ) := W (k/H) * conj (χ k)
  have he (k : ℤ) (hk : k ∉ shiftsBox (4*H)) : f k = 0 := by
    by_cases hz : k = 0
    · simp [f,hz,χ.map_zero' hq]
    have hu : 4*H < (k.natAbs:ℝ) :=
      lt_of_not_ge fun hb => hk ((box_mem (by positivity)).mpr ⟨hz,hb⟩)
    have h₀ : 4 < |(k:ℝ)/H| := by
      rw [abs_div,abs_of_pos hH,lt_div_iff₀ hH]
      simpa using hu
    unfold f
    rw [hw _ h₀,zero_mul]
  have h₁ : ∑ k ∈ shiftsBox (4*H) with d ∣ k.natAbs, f k =
      ∑' k : ℤ, if d ∣ k.natAbs then f k else 0 := by
    rw [sum_filter,tsum_eq_sum (s := shiftsBox (4*H))]
    intro k hk
    simp only [he k hk,ite_self]
  refine h₁.trans ?_
  rw [tsum_multiples hd.ne',Ksum,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  dsimp only [f]
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_mul,Int.cast_natCast,map_mul,map_mul,
    div_div_eq_mul_div,mul_comm (k:ℝ)]
  ring

theorem gate_multiples (hw : Compact W) (hH : 0 < H) (hq : q ≠ 1)
    (hm : 0 < m) (hh : h ∈ m.divisors) (χ : DC q) :
    ∑ k ∈ shiftsBox (4*H), gate m h k.natAbs * (W (k/H) * conj (χ k)) =
      ∑ g ∈ (m/h).divisors, (moebius g : ℂ) *
        (conj (χ (↑(g*h:ℕ))) * Ksum W (H/(g*h:ℕ)) χ) := by
  simp only [gate,gcd_gate hm (Nat.dvd_of_mem_divisors hh),sum_mul]
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun g hg => ?_
  rw [← box_multiples hw hH hq
    (Nat.mul_pos (Nat.pos_of_mem_divisors hg) (Nat.pos_of_mem_divisors hh))]
  simp only [sum_filter,mul_sum,mul_ite,mul_zero]

theorem signed_select (he : 0 < e) (ht : 0 < t₀) (k : ℤ) (r : ℕ) :
    (∑ h ∈ (e*t₀).divisors, residue e t₀ h r * gate (e*t₀) h k.natAbs) =
      select e (-(k*r)) * factor t₀ (-(k*r)) := by
  obtain ⟨c,hc⟩ : ∃ c : Sign, orient c k.natAbs = k := by
    rcases le_total 0 k with hk|hk
    · exact ⟨.even,by simp [orient,abs_of_nonneg hk]⟩
    · exact ⟨.odd,by simp [orient,abs_of_nonpos hk]⟩
  rw [group_residue he ht c,hc]


def cellWeight (r e u i t : ℕ) (b : ℕ → ℂ) (W : 𝓢(ℝ,ℂ)) (H : ℝ) (χ : DC q) :=
  ∑ k ∈ shiftsBox (4*H), W (k/H) * scalar e u i t b (-(k*r)) * conj (χ k)

def prefactor (u i t : ℕ) (b : ℕ → ℂ) :=
  b (u*(i*t)) * u.totient * (i / (i.totient : ℂ))

theorem cellWeight_eq (hw : Compact W) (hH : 0 < H) (hq : q ≠ 1)
    (he : 0 < e) (ht : 0 < t₀) (χ : DC q) :
    cellWeight r e u₀ i t₀ b W H χ =
      prefactor u₀ i t₀ b * ∑ h ∈ (e*t₀).divisors, residue e t₀ h r *
        ∑ g ∈ (e*t₀/h).divisors, (moebius g : ℂ) *
          (conj (χ (↑(g*h:ℕ))) * Ksum W (H/(g*h:ℕ)) χ) := by
  let G (h : ℕ) := ∑ k ∈ shiftsBox (4*H), gate (e*t₀) h k.natAbs * (W (k/H) * conj (χ k))
  calc
    _ = prefactor u₀ i t₀ b * ∑ h ∈ (e*t₀).divisors, residue e t₀ h r * G h := by
      unfold G cellWeight
      simp only [mul_sum]
      rw [sum_comm (s := (e*t₀).divisors)]
      refine sum_congr rfl fun k _ => ?_
      rw [scalar,← signed_select he ht k r]
      simp only [prefactor,mul_sum,sum_mul]
      exact sum_congr rfl fun h _ => by ring
    _ = _ := by
      congr 1
      refine sum_congr rfl fun h hh => ?_
      exact congrArg (residue e t₀ h r * ·) (gate_multiples hw hH hq (Nat.mul_pos he ht) hh χ)

theorem cellWeight_le [NeZero q] (hw : Compact W) (hH : 0 < H) (hq : q ≠ 1)
    (he : 0 < e) (ht : Squarefree t₀) (hT : Bounds T K) (heT : (e:ℝ) ≤ T)
    (hb : ‖prefactor u₀ i t₀ b‖ ≤ C) (χ : DC q) :
    ‖cellWeight r e u₀ i t₀ b W H χ‖ ≤ C *
      ∑ h ∈ (e*t₀).divisors, (K/e) * ∑ g ∈ (e*t₀/h).divisors, ‖Ksum W (H/(g*h:ℕ)) χ‖ := by
  have hc := (norm_nonneg _).trans hb
  have hk := hT.pos
  rw [cellWeight_eq hw hH hq he (Nat.pos_of_ne_zero ht.ne_zero),norm_mul]
  refine mul_le_mul hb ((norm_sum_le _ _).trans ?_) (norm_nonneg _) hc
  refine sum_le_sum fun h _ => ?_
  rw [norm_mul]
  refine mul_le_mul (residue_le hT he heT ht _ _) ((norm_sum_le _ _).trans ?_)
    (norm_nonneg _) (by positivity)
  refine sum_le_sum fun g _ => ?_
  rw [norm_mul,norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_left (by positivity) (norm_moebius_le g)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))

end Vaughan

end
end PrimeVariance
