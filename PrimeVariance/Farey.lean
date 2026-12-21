module

public import PrimeVariance.Grid
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Circular spacing for rational points with related denominators -/

open Finset
open scoped Classical
noncomputable section
namespace PrimeVariance
namespace Farey
@[expose] public section

variable {ι : Type*} (q : ι → ℕ)

/-- Every reduced residue with its own denominator, including 0/1. -/
abbrev Points := Σ i : ι, (ZMod (q i))ˣ

def freq (u : Points q) : ℝ := (u.2.val.val : ℝ) / q u.1

variable [∀ i, NeZero (q i)]

theorem freq_range (u : Points q) : 0 ≤ freq q u ∧ freq q u < 1 := by
  have hp := NeZero.pos (q u.1)
  unfold freq
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  exact_mod_cast u.2.val.val_lt

theorem freq_injective (hq : Function.Injective q) : Function.Injective (freq q) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  have hi := NeZero.pos (q i)
  have hj := NeZero.pos (q j)
  change (u.val.val : ℝ) / q i = (v.val.val : ℝ) / q j at he
  rw [div_eq_div_iff (by positivity) (by positivity)] at he
  have h : u.val.val * q j = v.val.val * q i := by exact_mod_cast he
  have h₁ : q i ∣ q j := (ZMod.val_coe_unit_coprime u).symm.dvd_of_dvd_mul_left
    (by rw [h]; exact dvd_mul_left _ _)
  have h₂ : q j ∣ q i := (ZMod.val_coe_unit_coprime v).symm.dvd_of_dvd_mul_left
    (by rw [← h]; exact dvd_mul_left _ _)
  have hij := hq (Nat.dvd_antisymm h₁ h₂)
  subst j
  have huv := Units.ext (ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_right hi h))
  rw [huv]

theorem freq_ne (hq : Function.Injective q) {u v : Points q} (hne : u ≠ v) (k : ℤ) :
    freq q u - freq q v - k ≠ 0 := by
  obtain ⟨hu,hu'⟩ := freq_range q u
  obtain ⟨hv,hv'⟩ := freq_range q v
  intro h
  have h₁ : -1 < k := by exact_mod_cast (show -1 < (k : ℝ) by linarith)
  have h₂ : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  have hk : k = 0 := by omega
  rw [hk, Int.cast_zero] at h
  exact hne (freq_injective q hq (by linarith))

theorem freq_grid {D : ℕ} (u : Points q) (hD : q u.1 ∣ D) :
    ∃ k : ℤ, (D : ℝ) * freq q u = k := by
  obtain ⟨l,rfl⟩ := hD
  have hp := NeZero.pos (q u.1)
  refine ⟨(l * u.2.val.val : ℕ), ?_⟩
  unfold freq
  push_cast
  field_simp

variable [Fintype ι]

/-- It is enough for each pair of denominators to have a small common multiple. -/
def CommonBound (B : ℝ) : Prop :=
  ∀ i j, ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ∧ q i ∣ D ∧ q j ∣ D

theorem freq_separated {B : ℝ} (hq : Function.Injective q) (hB : CommonBound q B) :
    Grid.Separated univ (freq q) B := by
  intro u _ v _ hne k
  obtain ⟨D,hD,hDB,hi,hj⟩ := hB u.1 v.1
  obtain ⟨m,hm⟩ := freq_grid q u hi
  obtain ⟨n,hn⟩ := freq_grid q v hj
  have h : (D : ℝ) * (freq q u - freq q v - k) = ((m - n - D * k : ℤ) : ℝ) := by
    rw [mul_sub, mul_sub, hm, hn]
    push_cast
    rfl
  have hp : (0 : ℝ) < D := by exact_mod_cast hD
  have hne' : m - n - D * k ≠ (0 : ℤ) := by
    intro hz
    rw [hz, Int.cast_zero] at h
    exact (mul_ne_zero hp.ne' (freq_ne q hq hne k)) h
  have h1 : (1 : ℤ) ≤ |m - n - D * k| := (abs_pos.mpr hne' : 0 < |m - n - D * k|)
  apply le_trans _ (mul_le_mul_of_nonneg_right hDB (abs_nonneg _))
  rw [← abs_of_pos hp, ← abs_mul, h]
  exact_mod_cast h1

theorem sieve {B M : ℝ} (hq : Function.Injective q) (hB : CommonBound q B)
    (hB₀ : 0 ≤ B) (hM : 1 ≤ M) (t : Finset ℤ) (a : ℤ)
    (ht : ∀ m ∈ t, a ≤ m ∧ (m : ℝ) ≤ a + M) :
    SieveBound univ t (fun u m => phase (m * freq q u)) (28 * M + 4 * B) := by
  apply Grid.additive hB₀ hM (show 0 < ∏ i, q i from prod_pos fun i _ => NeZero.pos _)
    _ (freq_separated q hq hB) t a ht
  exact fun u _ => freq_grid q u (dvd_prod_of_mem q (mem_univ _))

end
end Farey
end PrimeVariance
