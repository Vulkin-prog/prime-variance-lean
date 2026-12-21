module

public import PrimeVariance.ConductorDensity
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The number of primitive characters of either parity in a dyadic block

The main proof only needs two-sided bounds up to constants. Here two
successive Möbius inversions give an explicit error and the leading
coefficient used in the written argument for Corollary 12.2.
-/

open Filter Finset ArithmeticFunction
open scoped Classical Real Moebius Topology
noncomputable section
namespace PrimeVariance.Fractional
@[expose] public section

open Mixed
variable {X Q A B C : ℝ} {a b d m n : ℕ} {u : ℕ → ℝ}

def mobTerm (n : ℕ) := (moebius n:ℝ) / (n:ℝ)^2

theorem mobius_value : HasSum mobTerm (6 / π^2) := by
  have hs : 1 < (2:ℂ).re := by norm_num
  have h := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs,riemannZeta_two] at h
  have hv := (LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : LSeries (fun n => (moebius n:ℂ)) 2 = ↑(6 / π^2:ℝ) := by
    refine (mul_left_cancel₀ (show (π:ℂ)^2/6 ≠ 0 by positivity)) ?_
    rw [h]
    push_cast
    field_simp
  rw [he] at hv
  apply Complex.hasSum_ofReal.mp
  unfold LSeriesHasSum at hv
  convert hv using 1
  funext n
  by_cases hn : n = 0 <;> simp [mobTerm,LSeries.term,hn,Complex.cpow_ofNat]

theorem mobTerm_bound (n : ℕ) : |mobTerm n| ≤ 1 / (n:ℝ)^2 := by
  rw [mobTerm,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (abs_moebius_le_one (n:=n))) (sq_nonneg _)

theorem tail_step {k : ℕ} (hk : 0 < k) :
    |mobTerm (k+1)| ≤ 1 / (k:ℝ) - 1 / (↑k + 1:ℝ) := by
  refine (mobTerm_bound (k+1)).trans ?_
  push_cast
  have hk' : 0 < (k:ℝ) := by positivity
  field_simp
  nlinarith

theorem initial_as_range (u : ℕ → ℝ) (hu : u 0 = 0) (X : ℝ) :
    ∑ d ∈ initial X, u d = ∑ n ∈ range (⌊X⌋₊+1), u n := by
  have hh : initial X = Ico 1 (⌊X⌋₊+1) := by
    ext d; simp [initial]
  rw [hh,sum_Ico_eq_sub u (by omega)]
  simp [hu]

theorem finite_tail (hn : 0 < n) (hm : n ≤ m) :
    |(∑ k ∈ range (m+1), mobTerm k) - ∑ k ∈ range (n+1), mobTerm k| ≤
      1 / (n:ℝ) - 1 / (m:ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_range_succ _ (m+1),add_sub_right_comm]
    refine (abs_add_le _ _).trans ((add_le_add ih (tail_step (hn.trans_le hm))).trans ?_)
    push_cast
    linarith

theorem mobius_sum (h : 1 ≤ X) :
    |(∑ k ∈ initial X, mobTerm k) - 6/π^2| ≤ 2/X := by
  have hx : 0 < X := by linarith
  have hn : 0 < ⌊X⌋₊ := (Nat.one_le_floor_iff X).mpr h
  have hn' : 1 ≤ (⌊X⌋₊:ℝ) := by exact_mod_cast hn
  rw [initial_as_range mobTerm (by simp [mobTerm]), abs_sub_comm]
  have ht := mobius_value.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto ((ht.sub_const _).abs)
  filter_upwards [eventually_ge_atTop ⌊X⌋₊] with m hm
  refine (finite_tail hn hm).trans ?_
  refine (sub_le_self _ (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) hx]
  linarith [Nat.lt_floor_add_one X]

def subtotal (u : ℕ → ℝ) (X : ℝ) := ∑ d ∈ initial X, u d

def invert (u : ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ n.divisors, (moebius d:ℝ) * u (n/d)

theorem subtotal_invert (u : ℕ → ℝ) (hX : 0 ≤ X) :
    subtotal (invert u) X =
      ∑ d ∈ initial X, (moebius d:ℝ) * subtotal u (X/d) := by
  unfold subtotal invert
  rw [sum_pairs (within_initial X) (fun d m => (moebius d:ℝ) * u m)]
  refine sum_congr rfl fun d hd => ?_
  have hd' := (within_initial X d hd).1
  have h₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd'
  have he : partners (initial X) X d = initial (X/d) := by
    ext m
    rw [partners,mem_filter,mem_initial hX,mem_initial hX,
      mem_initial (by positivity),le_div_iff₀ (by positivity),Nat.cast_mul]
    constructor
    · exact fun h => ⟨h.1.1,by rw [mul_comm]; exact h.2.2⟩
    · intro h
      refine ⟨⟨h.1,?_⟩, Nat.mul_pos hd' h.1,by rw [mul_comm]; exact h.2⟩
      exact (le_mul_of_one_le_right (Nat.cast_nonneg _) h₁).trans h.2
  rw [he,mul_sum]

theorem basic_inversions :
    invert (fun n => (n:ℝ)) = (fun n => (n.totient:ℝ)) ∧
    invert (fun n => (n.totient:ℝ)) = (fun n => (phiStar n:ℝ)) := by
  constructor
  · funext n
    have hh := DFunLike.congr_fun moebius_mul_coe_id n
    rw [ArithmeticFunction.mul_apply] at hh
    simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.id_apply,
      ArithmeticFunction.totient_apply] at hh
    rw [Nat.sum_divisorsAntidiagonal (fun a b => moebius a * (b:ℤ))] at hh
    unfold invert
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hh
  · funext n
    unfold invert
    simp only [phiStar, ArithmeticFunction.mul_apply,ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.totient_apply]
    rw [Nat.sum_divisorsAntidiagonal
      (fun a b => moebius a * (b.totient:ℤ))]
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast]

theorem reciprocal_sum (h : 1 ≤ X) :
    (∑ d ∈ initial X, (d:ℝ)⁻¹) ≤ 1 + Real.log X := by
  simpa only [initial,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
    harmonic_floor_le_one_add_log X h

/-- Apply Möbius inversion once. The assumed error may use a constant valid up
to X. This lets us keep the logarithmic factors without changing parameters. -/
theorem inverse_error (hX : 1 ≤ X) (hA : |A| ≤ 1) (hC : 0 ≤ C)
    (hu : ∀ y : ℝ, 1 ≤ y → y ≤ X → |subtotal u y - A*y^2| ≤ C*y) :
    |subtotal (invert u) X - (A*(6/π^2))*X^2| ≤
      (C*(1+Real.log X)+2)*X := by
  have hx : 0 < X := by linarith
  let T := ∑ d ∈ initial X, mobTerm d
  have he : |subtotal (invert u) X - T*(A*X^2)| ≤ C*X*(1+Real.log X) := by
    unfold T
    rw [subtotal_invert u hx.le,sum_mul,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h₀ := mul_le_mul_of_nonneg_left (reciprocal_sum hX) (show 0 ≤ C*X by positivity)
    rw [mul_sum] at h₀
    refine le_trans (sum_le_sum ?_) h₀
    intro d hd
    obtain ⟨hd₀,h₁⟩ := within_initial X d hd
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd₀
    have hₘ : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
    have hi := hu (X/d) ((le_div_iff₀ (by positivity)).mpr (by simpa using h₁))
      (div_le_self hx.le hd')
    rw [show (moebius d:ℝ) * subtotal u (X/d) - mobTerm d * (A*X^2) =
      (moebius d:ℝ) * (subtotal u (X/d) - A*(X/d)^2) by
        unfold mobTerm; ring, abs_mul]
    exact (mul_le_mul hₘ hi (abs_nonneg _) zero_le_one).trans_eq (by ring)
  have ht : |T*(A*X^2) - A*(6/π^2)*X^2| ≤ 2*X := by
    rw [show T*(A*X^2) - A*(6/π^2)*X^2 = (T-6/π^2)*A*X^2 by ring,abs_mul,abs_mul,
      abs_of_nonneg (sq_nonneg X)]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul (mobius_sum hX) hA (abs_nonneg _) (by positivity)) (sq_nonneg X)).trans_eq ?_
    field_simp
  exact (abs_sub_le _ (T*(A*X^2)) _).trans ((add_le_add he ht).trans_eq (by ring))

theorem line_error (hX : 1 ≤ X) :
    |subtotal (fun n => (n:ℝ)) X - 1/2*X^2| ≤ 1*X := by
  have hx : 0 ≤ X := by linarith
  have hx' := Nat.floor_le hx
  have hx'' := Nat.lt_floor_add_one X
  have ha := sum_range_id_mul_two (⌊X⌋₊+1)
  rw [Nat.add_sub_cancel] at ha
  have he := congrArg (Nat.cast : ℕ → ℝ) ha
  push_cast at he
  rw [subtotal,initial_as_range _ (by simp)]
  have he₁ := mul_le_mul hx' (add_le_add_left hx' 1) (by positivity) hx
  have he₂ := mul_le_mul (show X-1 ≤ (⌊X⌋₊:ℝ) by linarith) hx''.le hx (by positivity)
  rw [abs_le]
  constructor <;> nlinarith only [he,he₁,he₂,hX]

theorem totient_error (hX : 1 ≤ X) :
    |subtotal (fun n => (n.totient:ℝ)) X - (1/2*(6/π^2))*X^2| ≤
      (3+Real.log X)*X := by
  have hi := inverse_error (u:=fun n => (n:ℝ)) (C:=1) (A:=1/2)
    hX (by norm_num) (by norm_num) (fun _ hy _ => line_error hy)
  rw [basic_inversions.1] at hi
  exact hi.trans_eq (by ring)

theorem primitive_error (hX : 1 ≤ X) :
    |subtotal (fun n => (phiStar n:ℝ)) X - (1/2*(6/π^2)^2)*X^2| ≤
      (5*(1+Real.log X)^2)*X := by
  have hl := Real.log_nonneg hX
  have hπ := Real.pi_gt_three
  have ha : |1/2*(6/π^2)| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    field_simp
    nlinarith
  have hi := inverse_error (u:=fun n => (n.totient:ℝ)) (C:=3+Real.log X)
    hX ha (by positivity) (fun y hy hy' => (totient_error hy).trans
      (mul_le_mul_of_nonneg_right (by gcongr) (by linarith)))
  rw [basic_inversions.2, show 1/2*(6/π^2)*(6/π^2) = 1/2*(6/π^2)^2 by ring] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith))

theorem difference_subtotal (hQ : 1 ≤ Q) (u : ℕ → ℝ) :
    ∑ d ∈ interval Q Q, u d = subtotal u (2*Q) - subtotal u Q := by
  have hQ' : 0 ≤ Q := by linarith
  have hs : initial Q ⊆ initial (2*Q) := by
    intro n hn
    obtain ⟨hn₀,h₁⟩ := within_initial Q n hn
    exact (mem_initial (by positivity) _).mpr ⟨hn₀, by linarith⟩
  have he : interval Q Q = initial (2*Q) \ initial Q := by
    ext d
    rw [mem_interval hQ' hQ',Finset.mem_sdiff,mem_initial (by positivity),mem_initial hQ']
    constructor
    · rintro ⟨ha,hb⟩
      have hd : (0:ℝ) < d := by linarith
      exact ⟨⟨by exact_mod_cast hd, by linarith⟩,fun h => ha.not_ge h.2⟩
    · rintro ⟨⟨hd,hb⟩,h⟩
      exact ⟨lt_of_not_ge (fun he => h ⟨hd,he⟩),by linarith⟩
  rw [he,sum_sdiff_eq_sub hs,subtotal,subtotal]

theorem block_parity_error (hQ : 1 ≤ Q) (σ : Sign) :
    |2*blockSize Q σ - ∑ q ∈ interval Q Q, (phiStar q:ℝ)| ≤ 4*Q := by
  have hn : 0 ≤ Q := by linarith
  rw [blockSize,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g:=fun _ => (2:ℝ)) ?_).trans ?_)
  · intro q hq
    have hu := (mem_interval hn hn q).mp hq
    have hq₀ : (0:ℝ) < q := by linarith [hu.1]
    have hq' : 0 < q := by exact_mod_cast hq₀
    have : NeZero q := ⟨hq'.ne'⟩
    rw [phiStar_eq_card, Int.cast_natCast]
    exact card_family_error q σ
  · have hc : #(interval Q Q) ≤ ⌊Q+Q⌋₊ := by
      simp only [interval,Nat.card_Ioc]; omega
    have hd := (Nat.cast_le (α:=ℝ)).mpr hc
    rw [sum_const,nsmul_eq_mul]
    linarith [Nat.floor_le (show 0 ≤ Q+Q by positivity)]

/-- A fully explicit form of the dyadic mass in the proof of Corollary 12.2,
valid for either parity, all real Q ≥ 1 and the right-closed interval. -/
theorem parity_mass (hQ : 1 ≤ Q) (σ : Sign) :
    |blockSize Q σ - (3/4*(6/π^2)^2)*Q^2| ≤ 10*Q*(1+Real.log (2*Q))^2 := by
  have hu := primitive_error hQ
  have hv := primitive_error (show 1 ≤ 2*Q by linarith)
  have he := block_parity_error hQ σ
  rw [difference_subtotal hQ] at he
  have hh : 1 ≤ (1+Real.log (2*Q))^2 := by
    nlinarith [Real.log_nonneg (show 1 ≤ 2*Q by linarith)]
  have hs : (1+Real.log Q)^2 ≤ (1+Real.log (2*Q))^2 := by
    have hl := Real.log_nonneg hQ
    have hl' := Real.log_le_log (by linarith : 0 < Q) (show Q ≤ 2*Q by linarith)
    gcongr
  have hq' : 0 ≤ Q := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hh hq'
  have h₂ := mul_le_mul_of_nonneg_right hs hq'
  rw [abs_le] at he hu hv ⊢
  constructor <;> linarith only [he.1,he.2,hu.1,hu.2,hv.1,hv.2,h₁,h₂,hq']

def parityCoefficient : ℝ := 3 / (4 * (∑' n : ℕ, (1:ℝ) / n^2)^2)

theorem parity_coefficient_eq : parityCoefficient = 3/4*(6/π^2)^2 := by
  rw [parityCoefficient,hasSum_zeta_two.tsum_eq]
  ring

theorem parity_mass_limit (σ : Sign) :
    Tendsto (fun Q => blockSize Q σ / Q^2) atTop (𝓝 parityCoefficient) := by
  have ht : Tendsto (fun Q : ℝ => 2 * Q) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have he : Tendsto (fun Q => (80:ℝ) * (Real.log (2*Q)^2 / (2*Q))) atTop (𝓝 0) := by
    simpa only [Real.rpow_two,Real.rpow_one,Function.comp_def,mul_zero] using
      (((isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp
        ht).const_mul 80)
  rw [parity_coefficient_eq]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ he)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)] with Q hQ hl
  change 1 ≤ Real.log (2*Q) at hl
  have hq : 0 < Q := by linarith
  rw [Real.norm_eq_abs, div_sub' (by positivity : Q^2 ≠ 0), abs_div,
    abs_of_pos (by positivity : 0 < Q^2),mul_comm (Q^2)]
  refine (div_le_div_of_nonneg_right (parity_mass hQ σ) (sq_nonneg Q)).trans ?_
  have hi : (1+Real.log (2*Q))^2 ≤ 4*Real.log (2*Q)^2 := by nlinarith
  field_simp
  rw [mul_comm Q 2]
  linarith only [hi]

end
end PrimeVariance.Fractional

#print axioms PrimeVariance.Fractional.parity_mass_limit
