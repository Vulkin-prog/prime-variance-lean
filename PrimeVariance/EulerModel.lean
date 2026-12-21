module

public import PrimeVariance.EulerTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite product model averaged over independent roots of unity -/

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
variable {m : ℕ} [NeZero m] {V : Box k} {i j : Fin k}
variable {S : Finset Nat.Primes} {α ε : ℝ}

abbrev Sample (S : Finset Nat.Primes) (m : ℕ) := S → ZMod m

def eulerModel (S : Finset Nat.Primes) (m q n : ℕ) [NeZero m] (H : ℝ) (V : Box k) :=
  ∏ p ∈ S, localMean m q p n H V

def multiFactor (q n : ℕ) (H : ℝ) (x : Sample S m) (v : Freq) :=
  ∏ p : S, factor q p.val n H (root (x p)) v

def integrand (q n : ℕ) (H L : ℝ) (w W : 𝓢(ℝ, ℂ)) (x : Sample S m) (v : Freq) :=
  spectral H L w W v * multiFactor q n H x v

def modelSum (q n : ℕ) (H L : ℝ) (w W : 𝓢(ℝ, ℂ)) (x : Sample S m) :=
  ∫ v, integrand q n H L w W x v

def avgPower {ι : Type*} [Fintype ι] (k : ℕ) (f : ι → ℂ) :=
  avg fun x => (‖f x‖^(2*k) : ℝ)

theorem bundle_mul (A B : Freq → ℂ) (V : Box k) :
    bundle (fun v => A v * B v) V = bundle A V * bundle B V := by
  simp only [bundle,prod_mul_distrib,map_mul]
  ring

theorem bundle_prod [Fintype ι] (A : ι → Freq → ℂ) (V : Box k) :
    bundle (fun v => ∏ i, A i v) V = ∏ i, bundle (A i) V := by
  simp only [bundle,prod_mul_distrib,← map_prod]
  rw [prod_comm (s := (univ : Finset (Fin k))),prod_comm (s := (univ : Finset (Fin k)))]

theorem model_average (S : Finset Nat.Primes) (m q n : ℕ) [NeZero m] (H : ℝ) (V : Box k) :
    eulerModel S m q n H V = avg (fun x : Sample S m => bundle (multiFactor q n H x) V) := by
  have he := avg_prod (fun p : S => fun x : ZMod m => bundle (factor q p.val n H (root x)) V)
  rw [eulerModel,← prod_coe_sort S]
  unfold multiFactor
  simp_rw [bundle_prod (fun p : S => factor q p.val n H _)]
  exact he.symm

theorem spectral_model (S : Finset Nat.Primes) (m q n : ℕ) [NeZero m]
    (H L : ℝ) (w W : 𝓢(ℝ, ℂ)) (V : Box k) :
    bundle (spectral H L w W) V * eulerModel S m q n H V =
      avg (fun x : Sample S m => bundle (integrand q n H L w W x) V) := by
  rw [model_average,← avg_left]
  exact avg_congr (fun _ => (bundle_mul _ _ _).symm)

theorem factor_continuous (q p n : ℕ) (H : ℝ) (z : ℂ) :
    Continuous (factor q p n H z) := by
  unfold factor
  split
  · unfold badFactor atten sH
    fun_prop
  · unfold goodFactor geometric attenHalf atten aH sH bH
    fun_prop

theorem multi_continuous (q n : ℕ) (H : ℝ) (x : Sample S m) :
    Continuous (multiFactor q n H x) := by
  unfold multiFactor
  exact continuous_finsetProd _ (fun _ _ => factor_continuous _ _ _ _ _)

theorem model_continuous (S : Finset Nat.Primes) (m q n : ℕ) [NeZero m] (H : ℝ) (k : ℕ) :
    Continuous (eulerModel (k := k) S m q n H) := by
  change Continuous (fun V : Box k => eulerModel S m q n H V)
  simp_rw [fun V : Box k => model_average S m q n H V]
  unfold avg
  exact (continuous_finsetSum _ (fun x _ => bundle_continuous (multi_continuous q n H x) k)).div_const _

theorem factor_bound (hp : 2 ≤ p) (hH : 0 < H) (hn : 2 ≤ n) (q : ℕ) (a : ZMod m) (v : Freq) :
    ‖factor q p n H (root a) v‖ ≤ 40 := by
  rw [factor]
  split
  · have hb := atten_bound (p := p) (by omega) (s := sH H v) (by simp; positivity)
    have hw := (prev_bound hp).trans (by linarith [radius_small hp] : (2:ℝ)*radius p^2 ≤ 1)
    rw [badFactor,div_eq_mul_inv]
    apply (norm_add_le _ _).trans
    rw [norm_one,norm_mul]
    nlinarith [norm_nonneg (atten p (sH H v)),norm_nonneg ((p:ℂ)-1)⁻¹]
  · exact (good_expansion hp hH hn a v).bound.trans (by norm_num)

theorem multi_bound (hH : 0 < H) (hn : 2 ≤ n) (q : ℕ) (x : Sample S m) (v : Freq) :
    ‖multiFactor q n H x v‖ ≤ 40^S.card := by
  rw [multiFactor,norm_prod]
  apply (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun p _ => factor_bound p.val.2.two_le hH hn q (x p) v)).trans_eq
  simp

theorem integrand_int (hw : HasCompactSupport (⇑w)) (hH : 2 ≤ H) (hn : 2 ≤ n)
    (W : 𝓢(ℝ, ℂ)) (L : ℝ) (q : ℕ) (x : Sample S m) :
    Integrable (integrand q n H L w W x) :=
  (spectral_int hH hw W L).mul_bdd (multi_continuous q n H x).aestronglyMeasurable
    (Eventually.of_forall (multi_bound (by linarith) hn q x))



theorem bundle_int {F : Freq → ℂ} (hF : Integrable F) (hc : Continuous F) (k : ℕ) :
    Integrable (bundle (k := k) F) := by
  have ht : Integrable (fun v : Points k => ∏ i, F (v i)) :=
    Integrable.fintype_prod (f := fun (_ : Fin k) (v : Freq) => F v)
      (μ := fun _ => volume) (fun _ => hF)
  have he : Integrable (fun v : Points k => conj (∏ i, F (v i))) := by
    refine ht.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with v; simp
  exact ht.mul_prod he

theorem bundle_integral (F : Freq → ℂ) (k : ℕ) :
    (∫ V : Box k, bundle F V) = (‖∫ v, F v‖^(2*k) : ℝ) := by
  unfold bundle
  rw [Measure.volume_eq_prod,integral_prod_mul (fun v : Points k => ∏ i, F (v i))
    (fun v : Points k => conj (∏ i, F (v i))),integral_conj,
    integral_fintype_prod_volume_eq_prod (fun (_ : Fin k) (v : Freq) => F v)]
  simp only [prod_const,card_univ,Fintype.card_fin,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    norm_pow,← pow_mul,Nat.mul_comm k]

theorem integrand_bundle (hw : HasCompactSupport (⇑w)) (hH : 2 ≤ H) (hn : 2 ≤ n)
    (W : 𝓢(ℝ, ℂ)) (L : ℝ) (q : ℕ) (x : Sample S m) (k : ℕ) :
    Integrable (bundle (k := k) (integrand q n H L w W x)) :=
  bundle_int (integrand_int hw hH hn W L q x)
    ((spectral_continuous hH hw W L).mul (multi_continuous q n H x)) _

theorem model_int (hw : HasCompactSupport (⇑w)) (hH : 2 ≤ H) (hn : 2 ≤ n)
    (W : 𝓢(ℝ, ℂ)) (L : ℝ) (q : ℕ) (S : Finset Nat.Primes) (m k : ℕ) [NeZero m] :
    Integrable fun V : Box k => bundle (spectral H L w W) V * eulerModel S m q n H V := by
  simp_rw [spectral_model,avg]
  exact (integrable_finsetSum univ (fun x _ => integrand_bundle hw hH hn W L q x k)).div_const _

theorem model_power (hw : HasCompactSupport (⇑w)) (hH : 2 ≤ H) (hn : 2 ≤ n)
    (W : 𝓢(ℝ, ℂ)) (L : ℝ) (q : ℕ) (S : Finset Nat.Primes) (m k : ℕ) [NeZero m] :
    (∫ V : Box k, bundle (spectral H L w W) V * eulerModel S m q n H V) =
      avgPower k (modelSum (S := S) (m := m) q n H L w W) := by
  simp_rw [spectral_model,avg,integral_div]
  rw [integral_finsetSum _ (fun x _ => integrand_bundle hw hH hn W L q x k)]
  simp only [bundle_integral,avgPower,avg,modelSum]

end Gaussian

end
end PrimeVariance
