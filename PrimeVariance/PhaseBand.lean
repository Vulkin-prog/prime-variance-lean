module

public import PrimeVariance.PhaseInversion
public import PrimeVariance.ScaledGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cutoff of the inverted model on the original smooth band -/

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

theorem compact_of_cutoff (hw : Mixed.Cutoff w J) : HasCompactSupport (⇑w) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := J)) ?_
  exact fun t ht => Set.Ioc_subset_Icc_self (hw t ht)

theorem bandWeight_range (hw : Mixed.Cutoff w 1) (hH : 0 < H) (hY : 0 < Y)
    (hl : 0 < l) (hv : bandWeight H Y w l ≠ 0) : Y < l ∧ (l:ℝ) ≤ Y * Real.exp H := by
  obtain ⟨hl',hu⟩ := hw _ hv
  have he : (0:ℝ) < l := by positivity
  rw [lt_div_iff₀ hH,zero_mul,sub_pos] at hl'
  rw [div_le_iff₀ hH,one_mul] at hu
  refine ⟨(Real.log_lt_log_iff hY he).mp hl',?_⟩
  rw [← Real.log_le_log_iff he (by positivity),Real.log_mul hY.ne' (Real.exp_pos H).ne',
    Real.log_exp]
  linarith

def nodes (s : Finset ℕ) (q : ℕ) := (locals q).sigma (slice s q)

theorem node_sum (s : Finset ℕ) (q : ℕ) (g : ℕ → ℕ → ℂ) :
    ∑ i ∈ nodes s q, g i.1 i.2 = ∑ a ∈ locals q, ∑ d ∈ slice s q a, g a d := by
  simp only [nodes,sum_sigma]

theorem node_mem {i : Σ _ : ℕ, ℕ} (h : i ∈ nodes s q) :
    i.1 ∈ locals q ∧ i.2.Coprime q ∧ i.1*i.2 ∈ s := by
  obtain ⟨ha,hd⟩ := mem_sigma.mp h
  exact ⟨ha,(mem_slice (Nat.pos_of_ne_zero (mem_locals.mp ha).2.2.ne_zero)).mp hd⟩

theorem node_pos {i : Σ _ : ℕ, ℕ} (h : i ∈ nodes (band Y P) q) :
    0 < i.1 ∧ 0 < i.2 :=
  by
    have hp := Nat.pos_of_ne_zero (mem_locals.mp (node_mem h).1).2.2.ne_zero
    exact ⟨hp,(Nat.mul_pos_iff_of_pos_left hp).mp (Nat.pos_of_ne_zero (band_sqfree (node_mem h).2.2).ne_zero)⟩

theorem node_upper (hP : 0 ≤ P) {i : Σ _ : ℕ, ℕ} (h : i ∈ nodes (band Y P) q) :
    (i.2:ℝ) ≤ P := by
  have he := ((mem_band hP _).mp (node_mem h).2.2).1.2
  exact le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (node_pos h).1) he

theorem nodes_card [NeZero q] (hs : ∀ l ∈ s, Squarefree l) : (nodes s q).card = s.card := by
  have he := sum_slices hs q (fun _ => (1:ℕ))
  simpa only [nodes,card_sigma,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using he.symm

def packet (s : Finset ℕ) (q : ℕ) (H Y : ℝ) (w : 𝓢(ℝ, ℂ)) (R : ℕ → ℂ) :=
  (√Y:ℂ) * ∑ i ∈ nodes s q, coeff H Y w i.1 i.2 * R i.2

def partialPoly (s T : Finset ℕ) (q : ℕ) (H Y : ℝ) (w W : 𝓢(ℝ, ℂ)) (Z : ℕ → ℂ) :=
  packet s q H Y w (fun d => ∑ j ∈ T, waveMode q Y W Z d j)

def indices (S : Finset Nat.Primes) (q n : ℕ) := (rad (coprimePart q S)^n).divisors

theorem indices_unit {j : ℕ} (hj : j ∈ indices S q n) : j.Coprime q :=
  ((rad_unit q S).pow_left n).coprime_dvd_left (Nat.dvd_of_mem_divisors hj)

theorem indices_pos {j : ℕ} (hj : j ∈ indices S q n) : 0 < j := Nat.pos_of_mem_divisors hj

theorem indices_cover (hs : cover S n) (hj : 0 < j) (hn : j ≤ n) (hc : j.Coprime q) :
    j ∈ indices S q n := Nat.mem_divisors.mpr ⟨hs.dvd_pow hj hn hc,pow_ne_zero _ (rad_pos _).ne'⟩

theorem slice_rad (hw : Mixed.Cutoff w 1) (hH : 0 < H) (hY : 0 < Y)
    (hP : P = Y*Real.exp H) (hp : P ≤ n) (hs : cover S n)
    (ha : a₀ ∈ locals q) (R : ℕ → ℂ) :
    ∑ d ∈ (rad (coprimePart q S)).divisors, coeff H Y w a₀ d * R d =
    ∑ d ∈ slice (band Y P) q a₀, coeff H Y w a₀ d * R d := by
  obtain ⟨haq,_,hsa⟩ := mem_locals.mp ha
  have ha0 := Nat.pos_of_ne_zero hsa.ne_zero
  have hp0 : 0 ≤ P := by rw [hP]; positivity
  symm
  apply sum_subset
  · intro d hd
    obtain ⟨hc,he⟩ := (mem_slice ha0).mp hd
    obtain ⟨⟨_,hu⟩,hd'⟩ := (mem_band hp0 _).mp he
    have hu' : d ≤ n := (Nat.le_mul_of_pos_left _ ha0).trans (by exact_mod_cast hu.trans hp)
    exact Nat.mem_divisors.mpr ⟨hs.dvd_sqfree
      (hd'.squarefree_of_dvd (dvd_mul_left _ _)) hu' hc,(rad_pos _).ne'⟩
  · intro d hd hne
    have hd0 := Nat.pos_of_mem_divisors hd
    have hc := (rad_unit q S).coprime_dvd_left (Nat.dvd_of_mem_divisors hd)
    have hsd := (rad_squarefree _).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    have hv : bandWeight H Y w (a₀*d) = 0 := by
      by_contra hv
      obtain ⟨hl,hu⟩ := bandWeight_range hw hH hY (Nat.mul_pos ha0 hd0) hv
      apply hne
      refine (mem_slice ha0).mpr ⟨hc,(mem_band hp0 _).mpr ⟨⟨hl.le,by rwa [hP]⟩,?_⟩⟩
      exact Nat.squarefree_mul_iff.mpr ⟨hc.symm.coprime_dvd_left haq,hsa,hsd⟩
    simp [coeff,hv]



theorem modelSum_raw (hq : 0 < q) (hq' : q ≤ n) (hs : cover S n) (H Y : ℝ)
    (w W : 𝓢(ℝ, ℂ)) (x : Sample S m) (v : Freq) :
    integrand q n H (Real.log Y) w W x v =
      ∑ a ∈ locals q, ∑ d ∈ (rad (coprimePart q S)).divisors,
        ∑ j ∈ indices S q n, raw H Y w W x a d j v := by
  rw [integrand,multiFactor_eq,rad_locals hs hq hq',doubleSum,sum_mul]
  simp only [mul_sum,raw,indices]

theorem modelSum_eq (hw : Mixed.Cutoff w 1) (hH : 2 ≤ H) (hY : 0 < Y)
    (hP : P = Y*Real.exp H) (hp : P ≤ n) (hq : 0 < q) (hq' : q ≤ n)
    (hs : cover S n) (W : 𝓢(ℝ, ℂ)) (x : Sample S m) :
    modelSum q n H (Real.log Y) w W x =
      partialPoly (band Y P) (indices S q n) q H Y w W (phaseN x) := by
  let R := rad (coprimePart q S)
  have hc := compact_of_cutoff hw
  have he (a : ℕ) (ha : a ∈ locals q) := Nat.pos_of_ne_zero (mem_locals.mp ha).2.2.ne_zero
  have hi (a : ℕ) (ha : a ∈ locals q) (d : ℕ) (hd : d ∈ R.divisors) :
      Integrable (fun v => ∑ j ∈ indices S q n, raw H Y w W x a d j v) :=
    integrable_finsetSum _ fun _ hj => raw_int (he a ha) (Nat.pos_of_mem_divisors hd)
      (indices_pos hj) hH hc Y W x
  rw [modelSum,partialPoly,packet,nodes,sum_sigma,mul_sum]
  simp_rw [modelSum_raw hq hq' hs]
  rw [integral_finsetSum _ (fun a ha => integrable_finsetSum _ (hi a ha))]
  apply sum_congr rfl
  intro a ha
  rw [integral_finsetSum _ (hi a ha),← slice_rad hw (by linarith) hY hP hp hs ha,mul_sum]
  apply sum_congr rfl
  intro d hd
  rw [integral_finsetSum _ (fun _ hj =>
    raw_int (he a ha) (Nat.pos_of_mem_divisors hd) (indices_pos hj) hH hc Y W x),mul_sum,mul_sum]
  exact sum_congr rfl fun _ hj => raw_integral (he a ha) (Nat.pos_of_mem_divisors hd)
    (indices_pos hj) (indices_unit hj) hH hc hY W x

end Gaussian

end
end PrimeVariance
