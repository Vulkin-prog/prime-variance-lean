module

public import PrimeVariance.ShiftDiagonal
public import PrimeVariance.CoreLower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A translated test on a band with two power margins -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section

namespace Cost

open Smooth
variable {X Y K D T J P Z L x : ℝ} {a d q : ℕ} {σ : Sign} {s : Finset ℕ} {Φ : 𝓢(ℝ, ℂ)}

theorem finite_shift [NeZero q] (h : Control X K) (hk : 3 ≤ K)
    (hz : Z ≤ X) (z : Scales Z q P (Z/q) D J)
    (hm : 0 < (family q σ).card)
    (hf : (q : ℝ) ≤ 4 * (family q σ).card * (q.divisors.card : ℝ) ^ 2)
    (hs : ∀ l ∈ s, Squarefree l)
    (hl : ∀ l ∈ s, Z / q * D^2 ≤ (l : ℝ) ∧ (l : ℝ) ≤ P) (Φ : 𝓢(ℝ, ℂ))
    (hb : ShiftControl X (Z/q) T D K Φ)
    {k : ℕ} (ht : K^2 * tailConstant (G σ (shift Φ T)) (k+1) * Z ^ 3 ≤ D ^ k) :
    mean q σ (fun χ => ‖test s sharp (shift Φ T) Z χ‖ ^ 2) ≤
      Z * (bandMass s * energy Φ + 37 * (K^2) ^ 10 / D) := by
  have hz' : 1 ≤ Z := (show (1:ℝ) ≤ q by exact_mod_cast z.q_one.le).trans z.q_le
  have hk' : K ≤ K^2 := le_self_pow₀ h.one (by decide)
  have he : energy (shift Φ T) ≤ K^2 := by
    rw [energy_shift]
    linarith [hb.energy_le,energy_nonneg Φ]
  have hl' (l : ℕ) (hl' : l ∈ s) : Z / q * D ≤ (l : ℝ) ∧ (l : ℝ) ≤ P :=
    ⟨(mul_le_mul_of_nonneg_left (le_self_pow₀ z.D_one (by decide : 2 ≠ 0))
      (zero_le_one.trans z.Y_one)).trans (hl _ hl').1,(hl _ hl').2⟩
  rw [← energy_shift Φ T]
  apply finite_of_diagonal (h.restrict hz' hz hk') z hm hf hs hl' _ he _ ht
  intro a ha hs' _
  exact shift_diagonal h hk z.q_one (z.q_le.trans hz) hs' (z.P_le.trans hz)
    (Nat.pos_of_ne_zero (mem_locals.mp ha).2.2.ne_zero)
    (slice_properties ha hs hl).2 hb J σ

theorem tail_shift (Φ : 𝓢(ℝ, ℂ)) (hL : 0 < L) :
    ∃ k : ℕ, ∀ᶠ X : ℝ in atTop, ∀ (T : ℝ) (σ : Sign) {Z : ℝ}, 0 < Z → Z ≤ X →
      (X ^ (L/25))^2 * tailConstant (G σ (shift Φ T)) (k+1) * Z ^ 3 ≤ (X ^ L) ^ k := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((2*(L/25)+4) / L)
  refine ⟨k, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (2 * tailConstant (𝓕 Φ) (k+1))] with X hX he T σ Z hz hzx
  have hX₀ := zero_lt_one.trans_le hX
  have hc : tailConstant (G σ (shift Φ T)) (k+1) ≤ X := by
    apply le_trans _ he
    unfold tailConstant
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (G_shift_seminorm _ _ _ _)
      (tsum_nonneg fun _ => by positivity)
  have nn := tailConstant_nonneg (G σ (shift Φ T)) (k+1)
  calc
    _ ≤ (X ^ (L/25))^2 * X * X ^ 3 := by gcongr
    _ = X ^ (2*(L/25) + 4) := by
      rw [Real.rpow_add hX₀, mul_comm 2, ← Real.rpow_mul_natCast hX₀.le]
      norm_num
      ring
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hX₀.le, mul_comm L]
      exact Real.rpow_le_rpow_of_exponent_le hX ((div_lt_iff₀ hL).mp hk).le


theorem power_budget (hL : 0 < L) :
    ∀ᶠ X : ℝ in atTop, 37*((X^(L/25))^2)^10/X^L ≤ X^(-L/10) := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (show 0 < L/10 by positivity)).eventually
      (eventually_ge_atTop 37)] with X hx h
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ ((X^(L/25))^2)^10)) (by positivity : 0 ≤ X^L)).trans_eq
  rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hx.le,
    ← Real.rpow_add hx,← Real.rpow_sub hx]
  congr 1
  norm_num
  ring

theorem shift_range (hΦ : Mixed.Cutoff Φ 1) (hL : 0 < L) :
    ∀ᶠ X : ℝ in atTop, ∀ {Y T : ℝ}, 1 ≤ Y → Y ≤ X → 0 ≤ T → T*Y ≤ 2*X →
      (X^L)^2 ≤ X → ShiftControl X Y T (X^L) (X^(L/25)) Φ := by
  obtain ⟨B,hB,h⟩ := shifted_sparse Φ
  have he := tendsto_rpow_atTop (show 0 < L/25 by positivity)
  filter_upwards [(tendsto_rpow_atTop hL).eventually (eventually_ge_atTop 8),
    he.eventually (eventually_ge_atTop (2*energy Φ)),he.eventually (eventually_ge_atTop B),
    eventually_ge_atTop 1] with X hd he' hb hx Y T hy hyx ht hty hu
  have hd' : 8*X^L ≤ X := (mul_le_mul_of_nonneg_right hd (by positivity)).trans (by rwa [← sq])
  have hd'' : 4*X^L ≤ X := by linarith
  refine ⟨hΦ,ht,hy,by linarith,?_,?_,he',?_⟩
  · rw [sq]
    exact mul_le_mul hd'' hyx (by linarith) (by linarith)
  · calc
      _ = 4*X^L * (T*Y) := by ring
      _ ≤ 4*X^L * (2*X) := mul_le_mul_of_nonneg_left hty (by positivity)
      _ = 8*X^L*X := by ring
      _ ≤ _ := by rw [sq]; gcongr
  · intro t σ u hu
    exact (h t σ u hu).trans (mul_le_mul_of_nonneg_right hb (by positivity))

theorem test_shift (s : Finset ℕ) (b : ℕ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (x Z : ℝ) (χ : DC q) :
    Mixed.testSum s b Φ x Z χ = test s b (shift Φ (x/Z)) Z χ := by
  simp only [Mixed.testSum, Mixed.testAt, Mixed.translate, sub_div, test, shift_apply]



/-- A power saving in the translated test cost. No lower bound on Z in terms
of X is needed beyond the nonempty band conditions. -/
theorem translated_subset (hΦ : Mixed.Cutoff Φ 1) (hL : 0 < L) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {Z x P : ℝ}, 0 < q → (q:ℝ) ≤ Z → Z ≤ X →
      q%4 ≠ 2 → 0 ≤ x → x ≤ 2*X → Z/q*(X^L)^2 ≤ P → P*X^L ≤ Real.sqrt Z →
      ∀ {s : Finset ℕ}, (∀ l ∈ s, Squarefree l) →
        (∀ l ∈ s, Z/q*(X^L)^2 ≤ (l:ℝ) ∧ (l:ℝ) ≤ P) → ∀ σ,
        mean q σ (fun χ => ‖Mixed.testSum s sharp Φ x Z χ‖^2) ≤
          Z*(bandMass s * energy Φ + X^(-L/10)) := by
  obtain ⟨k,ht⟩ := tail_shift Φ hL
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_family_lower.and (eventually_gt_atTop 1))
  have hk : 0 < L/25 := by positivity
  filter_upwards [ht,control_range hk,power_budget hL,shift_range hΦ hL,
    (tendsto_rpow_atTop hk).eventually (eventually_ge_atTop 3),
    (tendsto_rpow_atTop hL).eventually (eventually_ge_atTop (N:ℝ))]
    with X ht' h he hb hk' hN' q Z x P hq hqz hz h4 hx hxt hl hu s hsq hband σ
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hz' := hq'.trans hqz
  have hz₀ := zero_lt_one.trans_le hz'
  have hy : 1 ≤ Z/q := (one_le_div (by positivity)).mpr hqz
  have hD := Real.one_le_rpow h.scale hL.le
  have hh := le_self_pow₀ hD (by decide : 2 ≠ 0)
  have hlo := (mul_le_mul_of_nonneg_left hh (zero_le_one.trans hy)).trans hl
  have hp := (le_mul_of_one_le_left (sq_nonneg _) hy).trans hl
  have hp' := (le_mul_of_one_le_right ((sq_nonneg _).trans hp) hD).trans hu
  have hn := Nat.cast_le.mp (hN'.trans (hh.trans (hp.trans
    (hp'.trans (sqrt_le_q hz' hq hD hlo hu)))))
  obtain ⟨hf,hq₁⟩ := hN q hn
  obtain ⟨hm,hf'⟩ := hf h4 σ
  have : NeZero q := ⟨hq.ne'⟩
  have z := scales hz' hq₁ hqz hD hlo hu
  have hty : x/Z*(Z/q) ≤ 2*X := by
    rw [← mul_div_assoc,div_mul_cancel₀ _ hz₀.ne']
    exact (div_le_self hx hq').trans hxt
  have hb' := hb hy (z.Y_le.trans hz) (by positivity : 0 ≤ x/Z) hty (hp.trans (z.P_le.trans hz))
  simp only [test_shift]
  exact (finite_shift h hk' hz z hm hf' hsq hband Φ hb' (ht' _ σ hz₀ hz)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right he _) hz₀.le)



end Cost

end
end PrimeVariance
