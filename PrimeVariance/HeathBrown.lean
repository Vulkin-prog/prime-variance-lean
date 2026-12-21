module

public import PrimeVariance.Sixfold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Heath-Brown’s identity at depth three -/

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

open Vaughan
variable {C₀ D₀ : ArithmeticFunction ℝ}

variable {p₁ p₂ p₃ p₄ p₅ p₆ : Factor} {G H₀ G₁ G₂ : List Factor}

theorem long_mul (ha : Long A₀ x) (hb : Long B₀ y) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Long (A₀*B₀) (x*y) := by
  intro n hn
  refine Factor.vanish fun i j he hi hj => ?_
  have hi' : x < (i:ℝ) := lt_of_not_ge (fun h => hi (ha _ h))
  have hj' : y < (j:ℝ) := lt_of_not_ge (fun h => hj (hb _ h))
  have he' : x*y < (i:ℝ)*j := by gcongr
  rw [← Nat.cast_mul,he] at he'
  exact not_lt.mpr hn he'

theorem long_any (ha : Long A₀ x) (B : ArithmeticFunction ℝ) :
    Long (A₀*B) x := by
  intro n hn
  refine Factor.vanish fun i j he hi hj => ?_
  have hj' : 0 < j := Nat.pos_of_ne_zero (fun hh => hj (by simp [hh]))
  exact hi (ha _ ((Nat.cast_le.mpr ((Nat.le_mul_of_pos_right _ hj').trans_eq he)).trans hn))

def firstHB (V : ℝ) := low V muReal * ArithmeticFunction.log
def secondHB (V : ℝ) :=
  low V muReal * (low V muReal * (ones * ArithmeticFunction.log))
def thirdHB (V : ℝ) :=
  low V muReal * (low V muReal * (low V muReal * (ones * (ones * ArithmeticFunction.log))))
def tailHB (V : ℝ) := (high V muReal * ones)^3 * Λ

theorem heath_brown (V : ℝ) :
    Λ = (firstHB V + firstHB V + firstHB V) -
      (secondHB V + secondHB V + secondHB V) + thirdHB V + tailHB V := by
  have he : high V muReal * ones = 1 - low V muReal * ones := by
    rw [high,sub_mul,show muReal * ones = 1 from coe_moebius_mul_coe_zeta]
  have hl : ArithmeticFunction.log = Λ * ones := vonMangoldt_mul_zeta.symm
  rw [firstHB,secondHB,thirdHB,tailHB,he,hl]
  ring

theorem vanishing_tail (hv : 0 ≤ V) : Long (tailHB V) (V^3) := by
  have h := long_any (high_long muReal V) ones
  rw [tailHB,pow_succ,sq,pow_succ,sq]
  exact long_any (long_mul (long_mul h h hv hv) h (by positivity) hv) _

theorem heath_brown_twist (hv : 0 ≤ V) (hu : (j:ℝ) ≤ V^3)
    (ω : ι → ℕ → ℂ) (i : ι) :
    twistAt Λ j ω i = 3*twistAt (firstHB V) j ω i -
      3*twistAt (secondHB V) j ω i + twistAt (thirdHB V) j ω i := by
  have hz : twistAt (tailHB V) j ω i = 0 := by
    apply sum_eq_zero
    intro n hn
    simp [lift,vanishing_tail hv n ((within_initial _ _ hn).2.trans hu)]
  conv_lhs => rw [heath_brown V]
  simp only [twistAt_add,twistAt_sub,hz]
  ring

theorem triple_difference (h₁ : FourthDual F a₁ B) (h₂ : FourthDual F a₂ B)
    (h₃ : FourthDual F a₃ B) (hb : 0 ≤ B) :
    FourthDual F (fun i => 3*a₁ i - 3*a₂ i + a₃ i) (7^4*B) := by
  intro w hw
  let L := B * ∑ i ∈ F, w i^4
  have hl : 0 ≤ L := mul_nonneg hb (fourth_nonneg _ _)
  have he : total F w (fun i => 3*a₁ i - 3*a₂ i + a₃ i) ≤
      3*total F w a₁ + 3*total F w a₂ + total F w a₃ := by
    simp only [total,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have h := (norm_add_le (3*a₁ i - 3*a₂ i) (a₃ i)).trans
      (add_le_add_left (norm_sub_le _ _) _)
    rw [norm_mul,norm_mul,Complex.norm_ofNat] at h
    exact (mul_le_mul_of_nonneg_left h (hw i hi)).trans_eq (by ring)
  have hx := (root_criterion (total_nonneg hw _) hl).mp (h₁ w hw)
  have hy := (root_criterion (total_nonneg hw _) hl).mp (h₂ w hw)
  have hz := (root_criterion (total_nonneg hw _) hl).mp (h₃ w hw)
  have hc : total F w (fun i => 3*a₁ i - 3*a₂ i + a₃ i) ≤ 7*√(√L) := by
    linarith only [he,hx,hy,hz]
  refine (pow_le_pow_left₀ (total_nonneg hw _) hc 4).trans_eq ?_
  rw [mul_pow,sqrt4 L hl]
  unfold L
  ring


/-- The von Mangoldt polynomial satisfies the fourth-dual bound at every prefix. -/
theorem Frame.prime (fr : Frame F ω T V E K W₀) (hj : (j:ℝ) ≤ T) :
    FourthDual F (twistAt Λ j ω) (K^252*T^4*W₀*E^3) := by
  have hk := fr.kpos
  have hw := fr.wpos
  have he := fr.epos
  rcases Nat.eq_zero_or_pos j with rfl|hj₀
  · intro w _
    simp [Vaughan.total,twistAt,initial]
    exact mul_nonneg (by positivity) (fourth_nonneg _ _)
  have h₁ : FourthDual F (twistAt (firstHB V) j ω) (K^248*T^4*W₀*E^3) := by
    have hh := fr.sixfold hj₀ hj [low V muReal,ArithmeticFunction.log]
      (by simp [fr.elementary_mu,fr.elementary_log]) (by simp)
    simpa only [List.prod_cons,List.prod_nil,mul_one,firstHB] using hh
  have h₂ : FourthDual F (twistAt (secondHB V) j ω) (K^248*T^4*W₀*E^3) := by
    have hh := fr.sixfold hj₀ hj [low V muReal,low V muReal,ones,ArithmeticFunction.log]
      (by simp [fr.elementary_mu,fr.elementary_one,fr.elementary_log]) (by simp)
    simpa only [List.prod_cons,List.prod_nil,mul_one,secondHB] using hh
  have h₃ : FourthDual F (twistAt (thirdHB V) j ω) (K^248*T^4*W₀*E^3) := by
    have hh := fr.sixfold hj₀ hj
      [low V muReal,low V muReal,low V muReal,ones,ones,ArithmeticFunction.log]
      (by simp [fr.elementary_mu,fr.elementary_one,fr.elementary_log]) (by simp)
    simpa only [List.prod_cons,List.prod_nil,mul_one,thirdHB] using hh
  have hh := funext (heath_brown_twist fr.vpos.le (hj.trans fr.size.cube) ω)
  rw [hh]
  refine (triple_difference h₁ h₂ h₃ (by positivity)).mono ?_
  have h₇ : 7 ≤ K := by linarith [fr.large]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h₇ 4)
    (by positivity : 0 ≤ K^248*T^4*W₀*E^3)).trans_eq (by ring)

end Sift

end
end PrimeVariance
