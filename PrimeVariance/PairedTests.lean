module

public import PrimeVariance.RectanglePrices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the two large sieves to a common family bound -/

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

structure Tests (F : Finset ι) (w : ι → ℝ) (ω : ι → ℕ → ℂ) (T Y S E Δ K : ℝ) : Prop where
  large : 64 ≤ K
  logarithm : Real.log T ≤ K
  nonneg : ∀ i ∈ F, 0 ≤ w i
  unit : ∀ i ∈ F, ∀ n : ℕ, ‖ω i n‖ ≤ 1
  one : ∀ i ∈ F, ω i 1 = 1
  count : (F.card:ℝ) ≤ 4*space S E
  sieve : PolynomialSieve F ω (space S E)
  partial_bound : Prefix F ω (pointBound K S E)
  point : ∀ i ∈ F, w i ≤ pointBound K S E
  paired : ∀ N : ℝ, 1 ≤ N → N ≤ T → Weighted F w ω N (pairedCost K S E Y Δ N)

namespace Tests

variable (test : Tests F w ω T Y S E Δ K)
include test

theorem point_sum : ∑ i ∈ F, w i ≤ 4*space S E*pointBound K S E := by
  refine (sum_le_sum test.point).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right test.count (by unfold pointBound; positivity)

theorem medium (h : Scales T Z Y S E Δ R) (hs : S*R^2 ≤ Z) (hl : R^2 ≤ S) :
    Boxes F w ω T Z K (boxBound K T S E Δ R) := by
  apply boxes_of_weighted test.sieve (h.box_nonneg _)
  intro M N hn hm hu hp
  have hd := zero_le_one.trans h.capacity
  have hn' := zero_le_one.trans hn
  exact ⟨_,by positivity,weighted_of_max test.sieve hn test.nonneg test.point,
    h.price_medium test.large hs hl hn hm hu hp⟩

theorem long (h : Scales T Z Y S E Δ R) (hs : Z ≤ S*R^2) :
    Boxes F w ω T (Y*R^8) K (boxBound K T S E Δ R) := by
  apply boxes_of_weighted test.sieve (h.box_nonneg _)
  intro M N hn hm hu hp
  have hy := h.ypos
  have hd := h.dpos
  have he := zero_le_one.trans h.capacity
  have hn' := zero_le_one.trans hn
  have ht := hm.trans (hu.trans (div_le_self h.tpos.le h.yone))
  exact ⟨_,by unfold pairedCost; positivity,test.paired N hn ht,
    h.price_long test.large hs hn hm hu hp⟩

theorem paired_sum (h : Scales T Z Y S E Δ R) :
    ∑ i ∈ F, w i ≤ 4*K * (space S E * √(Y*Δ)) := by
  have hk : 1 ≤ K := by linarith [test.large]
  have hk' := zero_le_one.trans hk
  have hy := h.ypos
  have hd := h.dpos
  have hc := zero_le_one.trans h.capacity
  apply le_of_sq_le_sq _ (by positivity)
  have he : pairedCost K S E Y Δ 1 ≤ K^2*(Y*Δ)*(2*space S E) := by
    unfold pairedCost
    exact mul_le_mul_of_nonneg_left (by linarith [h.tariff]) (by positivity)
  refine (weight_sum test.one (test.paired 1 le_rfl h.tone)).trans ?_
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg F.card)).trans ?_
  refine (mul_le_mul_of_nonneg_right test.count (by positivity :
    0 ≤ K^2*(Y*Δ)*(2*space S E))).trans ?_
  rw [mul_pow,mul_pow (space S E),Real.sq_sqrt (by positivity)]
  linarith [show 0 ≤ K^2*(Y*Δ)*(space S E)^2 by positivity]

theorem choose (h : Scales T Z Y S E Δ R) (hl : R^2 ≤ S) :
    ∃ U, 1 ≤ U ∧ U ≤ Z ∧ Boxes F w ω T U K (boxBound K T S E Δ R) ∧
      U * pointBound K S E * (∑ i ∈ F, w i) ≤ 4*K^4 * target T S E Δ R := by
  have hk : 1 ≤ K := by linarith [test.large]
  have hk' := zero_le_one.trans hk
  have hz := h.zpos
  have hr := h.rpos
  have hy := h.ypos
  have hp : 0 ≤ pointBound K S E := by unfold pointBound; positivity
  rcases le_total (S*R^2) Z with hs | hs
  · refine ⟨Z,h.zone,le_rfl,test.medium h hs hl,?_⟩
    refine (mul_le_mul_of_nonneg_left test.point_sum
      (show 0 ≤ Z*pointBound K S E by positivity)).trans ?_
    have he := mul_le_mul_of_nonneg_left (h.medium_linear hs)
      (show 0 ≤ 4*K^4 by positivity)
    have ht := Real.sq_sqrt (mul_nonneg h.spos.le h.epos.le)
    unfold pointBound
    linarith only [he,congrArg (fun x : ℝ => 4*K^4*Z*space S E*x) ht]
  · refine ⟨Y*R^8,h.yone,h.room hs,test.long h hs,?_⟩
    refine (mul_le_mul_of_nonneg_left (test.paired_sum h)
      (show 0 ≤ Y*R^8*pointBound K S E by positivity)).trans ?_
    calc
      _ = 4*K^3*((Y*R^8)*√(S*E) * (space S E * √(Y*Δ))) := by unfold pointBound; ring
      _ ≤ _ := mul_le_mul (by gcongr; norm_num) (h.long_linear hs) (by
        have := h.capacity; have := zero_lt_one.trans_le h.capacity; positivity) (by positivity)

end Tests


theorem Tests.estimate (test : Tests F w ω T Y S E Δ K) (h : Scales T Z Y S E Δ R)
    (hl : R^2 ≤ S) (hj : (j:ℝ) ≤ T) :
    total F w (twistAt Λ j ω) ≤ K^16*target T S E Δ R := by
  obtain ⟨U,hu,hz,hb,hp⟩ := test.choose h hl
  have hk := test.large
  have hk' : 1 ≤ K := by linarith
  have he : Method F w ω (space S E) T U K (pointBound K S E) (boxBound K T S E Δ R) :=
    ⟨h.tone,hu,by linarith,test.logarithm,by unfold pointBound; positivity,
      h.box_nonneg _,test.nonneg,test.unit,test.sieve,test.partial_bound,hb⟩
  apply (he.estimate hz (h.height (zero_lt_one.trans_le hu) hz) hj).trans
  have ht : boxBound K T S E Δ R * √T = K^8 * target T S E Δ R := by
    unfold boxBound target
    rw [show K^8*√T*S*Δ*E/R*√T = K^8*(√T)^2*S*Δ*E/R by ring,Real.sq_sqrt h.tpos.le]
    ring
  have ha : 16*K^6 + 8*K^14 ≤ K^16 := by
    have hm := pow_le_pow_right₀ hk' (by decide : 6 ≤ 14)
    have hc := mul_le_mul_of_nonneg_right
      (show 24 ≤ K^2 by nlinarith) (show 0 ≤ K^14 by positivity)
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha h.target_pos.le)
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ 4*K^2 by positivity),
    congrArg (fun x : ℝ => 8*K^6*x) ht]

theorem Tests.trivial (test : Tests F w ω T Y S E Δ K) (hj : (j:ℝ) ≤ T)
    (ht : 0 ≤ T) : total F w (twistAt Λ j ω) ≤ (∑ i ∈ F, w i)*(T*K) := by
  have hk : 0 ≤ K := by linarith [test.large]
  rw [total,sum_mul]
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (test.nonneg i hi)
  have he : Within (initial j) T :=
    fun m hm => ⟨(within_initial _ _ hm).1,(within_initial _ _ hm).2.trans hj⟩
  rw [twistAt]
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _ ∈ initial j, K) ?_ ?_)
  · refine sum_le_sum fun n hn => ?_
    have h₀ := (he n hn).1
    rw [norm_mul,lift,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    exact (mul_le_of_le_one_right vonMangoldt_nonneg (test.unit _ hi _)).trans
      (vonMangoldt_le_log.trans ((Real.log_le_log (by positivity) (he n hn).2).trans test.logarithm))
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_within he ht) hk

theorem Tests.tiny (test : Tests F w ω T Y S E Δ K) (h : Scales T Z Y S E Δ R)
    (hs : S ≤ R^2) (hd : R^8 ≤ Δ) (hj : (j:ℝ) ≤ T) :
    total F w (twistAt Λ j ω) ≤ K^16*target T S E Δ R := by
  have hk := test.large
  have hr := h.rpos
  have hd' := h.dpos
  have he := h.epos
  have ht := h.tpos
  have hp := h.spos
  have hm : S*√(S*E)*R ≤ Δ := by
    apply le_of_sq_le_sq _ hd'.le
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    calc
      _ = S^3*R^2*E := by ring
      _ ≤ (R^2)^3*R^2*Δ := by have := h.divides; gcongr
      _ = R^8*Δ := by ring
      _ ≤ _ := by rw [sq]; gcongr
  have hn : 4*K^3 ≤ K^16 := by
    rw [show K^16 = K^13*K^3 by ring]
    exact mul_le_mul_of_nonneg_right
      ((by linarith : 4 ≤ K).trans (le_self_pow₀ (by linarith) (by decide : 13 ≠ 0))) (by positivity)
  refine (test.trivial hj ht.le).trans ((mul_le_mul_of_nonneg_right test.point_sum
    (by positivity : 0 ≤ T*K)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn h.target_pos.le)
  rw [target,← mul_div_assoc,le_div_iff₀ hr]
  unfold space pointBound
  linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ 4*K^3*T*S*E by positivity)]

end Vaughan

end
end PrimeVariance
