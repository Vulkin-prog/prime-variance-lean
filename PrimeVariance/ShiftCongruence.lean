module

public import PrimeVariance.FourthDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairs on a shifted interval in a multiplicative congruence -/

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

theorem eq_of_code (m : ℕ) {x y : ℕ}
    (hd : x/m = y/m) (hm : x ≡ y [MOD m]) : x = y := by
  calc x = m * (x / m) + x % m := (Nat.div_add_mod _ _).symm
    _ = m * (y / m) + y % m := congrArg₂ (· + ·) (congrArg (m * ·) hd) hm
    _ = y := Nat.div_add_mod _ _

theorem eq_of_slope (hh : 0 < h) (he : h*r₁ + k*l₂ = h*r₂ + k*l₁)
    (hd : l₁/(h/h.gcd k) = l₂/(h/h.gcd k)) : l₁ = l₂ ∧ r₁ = r₂ := by
  have hg := Nat.gcd_pos_of_pos_left k hh
  have hm : k*l₁ ≡ k*l₂ [MOD h] := by
    calc k*l₁ ≡ h*r₂ + k*l₁ [MOD h] := by simp [Nat.ModEq,Nat.add_mod]
         _ = h*r₁ + k*l₂ := he.symm
         _ ≡ k*l₂ [MOD h] := by simp [Nat.ModEq,Nat.add_mod]
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have hl : l₁ = l₂ := by
    apply eq_of_code _ hd
    apply Nat.ModEq.cancel_left_of_coprime hc
    apply Nat.ModEq.mul_left_cancel' hg.ne'
    rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact hm
  rw [hl] at he
  exact ⟨hl,Nat.eq_of_mul_eq_mul_left hh (Nat.add_right_cancel he)⟩

def congrPairs (q a m h k : ℕ) :=
  ((Ioc 0 m) ×ˢ (Ioc 0 m)).filter fun p =>
    (h : ZMod q) * (a + p.2) = k * (a + p.1)

theorem congr_card (hm : m^2 ≤ q) (hh : h ∈ Ioc 0 m) (hk : k ∈ Ioc 0 m) (a : ℕ) :
    (congrPairs q a m h k).card ≤ 2*(m/(h/h.gcd k)+1) := by
  obtain ⟨hh,hh'⟩ := mem_Ioc.mp hh
  obtain ⟨hk,hk'⟩ := mem_Ioc.mp hk
  have hq : 0 < q := lt_of_lt_of_le (by have : 0 < m := hh.trans_le hh'; positivity) hm
  let D (p : ℕ × ℕ) := h*p.2 + q - k*p.1
  have spec (p : ℕ × ℕ) (hp : p ∈ congrPairs q a m h k) :
      p.1 ≤ m ∧ D p < 2*q ∧ D p + k*p.1 = h*p.2 + q ∧
      (D p : ZMod q) = k*a - h*a := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hi,hj⟩ := mem_product.mp hp
    obtain ⟨hi,hi'⟩ := mem_Ioc.mp hi
    obtain ⟨_,hj'⟩ := mem_Ioc.mp hj
    have hu := (Nat.mul_le_mul hk' hi').trans (le_trans (sq m).symm.le hm)
    have hv := (Nat.mul_le_mul hh' hj').trans (le_trans (sq m).symm.le hm)
    have ht := Nat.mul_pos hk hi
    unfold D
    refine ⟨hi',by omega,by omega,?_⟩
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_mul,Nat.cast_mul,ZMod.natCast_self]
    rw [mul_add,mul_add] at he
    linear_combination he
  let C (p : ℕ × ℕ) := (D p / q,p.1/(h/h.gcd k))
  have hs : Set.MapsTo C (congrPairs q a m h k)
      ↑(range 2 ×ˢ range (m/(h/h.gcd k)+1)) := by
    intro p hp
    have h' := spec p hp
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr h'.2.1),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h'.1))⟩
  have hi : Set.InjOn C (congrPairs q a m h k) := by
    intro p hp r hr hpr
    obtain ⟨_,_,hd,he⟩ := spec p hp
    obtain ⟨_,_,hd',he'⟩ := spec r hr
    have heq : D p = D r := eq_of_code q (congrArg Prod.fst hpr)
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp (he.trans he'.symm))
    exact Prod.ext_iff.mpr (eq_of_slope (k := k) hh (by omega) (congrArg Prod.snd hpr))
  simpa only [card_product,card_range] using card_le_card_of_injOn C hs hi


theorem sum_gcd_le (hh : 0 < h) (m : ℕ) :
    ∑ k ∈ Ioc 0 m, h.gcd k ≤ h.divisors.card * m := by
  let S (d : ℕ) := (Ioc 0 m).filter fun k => h.gcd k = d
  have ht (k : ℕ) (_ : k ∈ Ioc 0 m) : h.gcd k ∈ h.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hh.ne'⟩
  rw [← sum_fiberwise_of_maps_to (g := Nat.gcd h) ht]
  apply le_trans (b := ∑ _ ∈ h.divisors, m) _ (by simp)
  refine sum_le_sum fun d hd => ?_
  have hpos := Nat.pos_of_mem_divisors hd
  have hm (i : ℕ) (hi : i ∈ S d) : d ∣ i := by
    rw [← (mem_filter.mp hi).2]
    exact Nat.gcd_dvd_right _ _
  have hs : (S d).card ≤ m/d := by
    have hc : Set.MapsTo (· / d) (S d) ↑(Ioc 0 (m/d)) := by
      intro i hi
      obtain ⟨hp,hu⟩ := mem_Ioc.mp (mem_filter.mp hi).1
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp (hm i hi)) hpos,Nat.div_le_div_right hu⟩
    have hi : Set.InjOn (· / d) (S d) := by
      intro i hi j hj he
      change i/d = j/d at he
      rw [← Nat.mul_div_cancel' (hm i hi),← Nat.mul_div_cancel' (hm j hj),he]
    simpa using card_le_card_of_injOn _ hc hi
  calc
    _ = ∑ _ ∈ S d, d := sum_congr rfl fun _ hi => (mem_filter.mp hi).2
    _ = (S d).card * d := by simp
    _ ≤ m/d * d := Nat.mul_le_mul_right _ hs
    _ ≤ m := Nat.div_mul_le_self _ _

theorem congr_one (hm : m^2 ≤ q) (hh : h ∈ Ioc 0 m) (hk : k ∈ Ioc 0 m) (a : ℕ) :
    ((congrPairs q a m h k).card : ℝ) ≤ 4*m*(1/(h:ℝ))*h.gcd k := by
  have hl := congr_card hm hh hk a
  obtain ⟨hh,hu⟩ := mem_Ioc.mp hh
  have hi := Nat.gcd_pos_of_pos_left k hh
  have he := Nat.mul_div_cancel' (Nat.gcd_dvd_left h k)
  have he' : h/h.gcd k ≤ m := (Nat.div_le_self _ _).trans hu
  have hr : (congrPairs q a m h k).card * h ≤ 4*m*h.gcd k := by
    have hc : (m/(h/h.gcd k)+1)*(h/h.gcd k) ≤ 2*m := by
      rw [add_mul,one_mul]
      exact (Nat.add_le_add (Nat.div_mul_le_self _ _) he').trans_eq (two_mul _).symm
    calc
      _ = (congrPairs q a m h k).card * (h.gcd k * (h/h.gcd k)) := by rw [he]
      _ ≤ 2*(m/(h/h.gcd k)+1)*(h.gcd k * (h/h.gcd k)) := Nat.mul_le_mul_right _ hl
      _ = 2*((m/(h/h.gcd k)+1)*(h/h.gcd k))*h.gcd k := by ring
      _ ≤ 2*(2*m)*h.gcd k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
      _ = 4*m*h.gcd k := by ring
  field_simp
  exact_mod_cast hr

theorem congr_total (hb : Bounds X K) (hm : m^2 ≤ q) (hx : (m:ℝ) ≤ X) (a : ℕ) :
    ∑ h ∈ Ioc 0 m, ∑ k ∈ Ioc 0 m, ((congrPairs q a m h k).card : ℝ) ≤
      4*K^2*m^2 := by
  have hs : Within (Ioc 0 m) X := fun _ hi =>
    ⟨(mem_Ioc.mp hi).1,(Nat.cast_le.mpr (mem_Ioc.mp hi).2).trans hx⟩
  have hk := hb.pos
  calc
    _ ≤ ∑ h ∈ Ioc 0 m, 4*K*m^2*(1/(h:ℝ)) := by
      refine sum_le_sum fun h hh => ?_
      have hg : ∑ k ∈ Ioc 0 m, (h.gcd k : ℝ) ≤ K*m := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right
          (hb.small (hs _ hh).1 (hs _ hh).2) (Nat.cast_nonneg m))
        exact_mod_cast sum_gcd_le (hs _ hh).1 m
      refine (sum_le_sum (fun k hk => congr_one hm hh hk a)).trans ?_
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (by ring)
    _ ≤ 4*K*m^2*K := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hb.harmonic _ hs) (by positivity)
    _ = _ := by ring

end Sift

end
end PrimeVariance
