module

public import PrimeVariance.PhaseCharacter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Grouping repeated products by their rational values -/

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
variable {ι : Type*} {δ : ℝ} {a₁ a₂ b₁ b₂ z t : ℂ}
variable {m : ℕ} [NeZero m] {V : Box k} {i₀ j₀ : Fin k}
variable {S : Finset Nat.Primes} {α ε : ℝ}
variable {d j e f l r₀ : ℕ} {P J : ℝ} {p₀ : Nat.Primes} {Z : ℕ → ℂ}
variable {s T : Finset ℕ} {a₀ : ℕ} {χ : DC q} {sign : Sign}

structure Phase (q : ℕ) (Z : ℕ → ℂ) : Prop where
  one : Z 1 = 1
  mul : ∀ {d j}, 0 < d → 0 < j → Z (d*j) = Z d * Z j
  unit : ∀ {d}, d.Coprime q → ‖Z d‖ = 1

theorem phase_char (χ : DC q) : Phase q (liftChar χ) := by
  refine ⟨by simp [liftChar],fun _ _ => by simp [liftChar],?_⟩
  intro d hd
  exact χ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime d q).mpr hd).unit

theorem phase_random (q : ℕ) (x : Sample S m) : Phase q (phaseN x) :=
  ⟨phaseN_one x,phaseN_mul x,fun _ => phaseN_norm x _⟩

theorem Phase.conj (h : Phase q Z) (hd : d.Coprime q) : Z d * star (Z d) = 1 := by
  rw [star_to_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,h.unit hd]
  norm_num

theorem Phase.prod (h : Phase q Z) {D : ι → ℕ} (T : Finset ι)
    (hd : ∀ i, 0 < D i) : Z (∏ i ∈ T, D i) = ∏ i ∈ T, Z (D i) := by
  induction T using Finset.induction_on with
  | empty => simp [h.one]
  | @insert i T hi ih =>
    rw [prod_insert hi,prod_insert hi,h.mul (hd i) (prod_pos (fun i _ => hd i)),ih]

theorem Phase.ratio_eq (h : Phase q Z) (hd : 0 < d) (hj : 0 < j) (he : 0 < e)
    (hf : 0 < f) (hju : j.Coprime q) (hfu : f.Coprime q) (hdf : d*f = e*j) :
    ratio Z d j = ratio Z e f := by
  have ha := congrArg Z hdf
  rw [h.mul hd hf,h.mul he hj] at ha
  have hb : Z f * conj (Z f) = 1 := h.conj hfu
  have hc : Z j * conj (Z j) = 1 := h.conj hju
  rw [ratio,ratio]
  calc
    _ = Z d * Z f * (conj (Z j) * conj (Z f)) := by
      rw [mul_mul_mul_comm,hb,mul_one]
    _ = _ := by
      rw [ha,mul_comm (conj (Z j)),mul_mul_mul_comm,hc,mul_one]

structure RatioTable (ι : Type*) (q : ℕ) (P J : ℝ) where
  num : ι → ℕ
  den : ι → ℕ
  num_pos : ∀ i, 0 < num i
  den_pos : ∀ i, 0 < den i
  num_le : ∀ i, (num i:ℝ) ≤ P
  den_le : ∀ i, (den i:ℝ) ≤ J
  num_unit : ∀ i, (num i).Coprime q
  den_unit : ∀ i, (den i).Coprime q

namespace RatioTable
variable (R : RatioTable ι q P J)

def key (i : ι) : ℚ := R.num i / (R.den i:ℚ)

theorem key_eq {i j : ι} : R.key i = R.key j ↔ R.num i * R.den j = R.num j * R.den i := by
  have hi := R.den_pos i
  have hj := R.den_pos j
  rw [key,key,div_eq_div_iff (by positivity) (by positivity)]
  norm_cast

abbrev Keys := Set.range R.key

def rep (t : R.Keys) : ι := t.property.choose

theorem key_rep (t : R.Keys) : R.key (R.rep t) = t.val := t.property.choose_spec

def box : FractionBox R.Keys q P J where
  num t := R.num (R.rep t)
  den t := R.den (R.rep t)
  num_pos _ := R.num_pos _
  den_pos _ := R.den_pos _
  num_unit _ := R.num_unit _
  den_unit _ := R.den_unit _
  num_le _ := R.num_le _
  den_le _ := R.den_le _
  distinct i j h he := by
    apply h
    apply Subtype.ext
    rw [← R.key_rep i,← R.key_rep j,key_eq,mul_comm (R.num (R.rep j))]
    exact he

def powers (k : ℕ) : RatioTable (Fin k → ι) q (P^k) (J^k) where
  num t := ∏ i, R.num (t i)
  den t := ∏ i, R.den (t i)
  num_pos _ := prod_pos (fun _ _ => R.num_pos _)
  den_pos _ := prod_pos (fun _ _ => R.den_pos _)
  num_le t := by
    rw [Nat.cast_prod]
    exact (prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => R.num_le _)).trans_eq (by simp)
  den_le t := by
    rw [Nat.cast_prod]
    exact (prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => R.den_le _)).trans_eq (by simp)
  num_unit _ := Nat.coprime_prod_left_iff.mpr (fun _ _ => R.num_unit _)
  den_unit _ := Nat.coprime_prod_left_iff.mpr (fun _ _ => R.den_unit _)

variable [Fintype ι]

def eval (c : ι → ℂ) (Z : ℕ → ℂ) := ∑ i, c i * ratio Z (R.num i) (R.den i)

def collected (c : ι → ℂ) (t : R.Keys) :=
  ∑ i ∈ univ with Set.rangeFactorization R.key i = t, c i

theorem eval_eq (c : ι → ℂ) (h : Phase q Z) :
    R.eval c Z = ∑ t, R.collected c t * ratio Z (R.box.num t) (R.box.den t) := by
  rw [eval,← Finset.sum_fiberwise _ (Set.rangeFactorization R.key)]
  apply sum_congr rfl
  intro t _
  rw [collected,sum_mul]
  apply sum_congr rfl
  intro i hi
  have he : R.key i = R.key (R.rep t) := by
    rw [key_rep,← (mem_filter.mp hi).2]
    rfl
  exact congrArg (c i * ·) (h.ratio_eq (R.num_pos _) (R.den_pos _) (R.num_pos _)
    (R.den_pos _) (R.den_unit _) (R.den_unit _) (R.key_eq.mp he))

theorem eval_pow (c : ι → ℂ) (h : Phase q Z) (k : ℕ) :
    R.eval c Z ^ k = (R.powers k).eval (fun t => ∏ i, c (t i)) Z := by
  have he := Fintype.prod_sum (fun (_ : Fin k) (i : ι) => c i * ratio Z (R.num i) (R.den i))
  rw [prod_const,card_univ,Fintype.card_fin] at he
  rw [eval,he,eval]
  apply sum_congr rfl
  intro t _
  simp only [powers,ratio,prod_mul_distrib,← map_prod,h.prod univ (fun _ => R.num_pos _),
    h.prod univ (fun _ => R.den_pos _)]
end RatioTable


end Gaussian

end
end PrimeVariance
