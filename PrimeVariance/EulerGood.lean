module

public import PrimeVariance.EulerBad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The value of the unramified factor on the surface -/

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

def edgeTerm (p : ℕ) (z : ℂ) (x : ℝ) := z * attenHalf p (axis x)
def edge (p : ℕ) (z : ℂ) (x : ℝ) :=
  (1-conj (edgeTerm p z x))⁻¹ - baseFactor p * edgeTerm p z x

theorem edgeTerm_norm (hp : 2 ≤ p) (hz : ‖z‖ = 1) (x : ℝ) :
    ‖edgeTerm p z x‖ = radius p := by
  rw [edgeTerm,norm_mul,hz,one_mul,attenHalf,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (radius_pos hp),norm_atten,axis_re]
  simp

theorem edge_identity (hp : 2 ≤ p) (hz : ‖z‖ = 1) (x : ℝ) :
    edge p z x * conj (edge p z x) = baseFactor p * conj (baseFactor p) := by
  let t := edgeTerm p z x
  have ht : ‖t‖ < 1 := (edgeTerm_norm hp hz x).trans_lt ((radius_le hp).trans_lt (by norm_num))
  have hs : t * conj t = 1/(p:ℂ) := by
    rw [mul_comm,Complex.conj_mul']
    simp only [t,edgeTerm_norm hp hz,← Complex.ofReal_pow,radius_sq,Complex.ofReal_inv,
      Complex.ofReal_natCast,one_div]
  have ha : 1-conj t ≠ 0 := one_sub_ne (by simpa using ht)
  have hb : 1-t ≠ 0 := one_sub_ne ht
  have he : edge p z x = baseFactor p * (1-t) / (1-conj t) := by
    change (1-conj t)⁻¹ - baseFactor p * t = _
    apply (eq_div_iff ha).mpr
    rw [sub_mul,inv_mul_cancel₀ ha]
    have hc := baseFactor_cancel hp
    rw [single,← hs] at hc
    linear_combination -hc
  rw [he,map_div₀,map_mul,map_sub,map_one,map_sub,map_one,starRingEnd_self_apply]
  field_simp

theorem near_half (hp : 2 ≤ p) (hH : 0 < H)
    (h : NearAxis (speed H V) z t) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖u * attenHalf p z - u * attenHalf p t‖ ≤ rate p H V := by
  have hd : 0 ≤ speed H V := by have := volume_pos V; unfold speed; positivity
  have hl := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (show 1 ≤ p by omega))
  rw [← mul_sub,attenHalf,attenHalf,← mul_sub,norm_mul,hu,one_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (radius_pos hp)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (radius_mem hp).2).trans
    ((h.atten_dist hp).trans (by unfold rate; gcongr; linarith))

theorem inverse_geom_dist (hz : ‖z‖ ≤ 3/4) (ht : ‖t‖ ≤ 3/4) (he : ‖z-t‖ ≤ D) (n : ℕ) :
    ‖geometric n z - (1-t)⁻¹‖ ≤ 4 * (3/4:ℝ)^(n+1) + 32*D := by
  have hd := (norm_nonneg _).trans he
  have hh : PairBound D 2 (1-z) (1-t) := by
    refine ⟨(norm_sub_le _ _).trans ?_,(norm_sub_le _ _).trans ?_,?_⟩
    · rw [norm_one]; linarith
    · rw [norm_one]; linarith
    · rw [sub_sub_sub_cancel_left,norm_sub_rev]; linarith
  have hw := (hh.inv (one_sub_ne (hz.trans_lt (by norm_num)))
    (one_sub_ne (ht.trans_lt (by norm_num))) ((inv_near_bound hz (by norm_num)).trans (by norm_num))
    ((inv_near_bound ht (by norm_num)).trans (by norm_num)) (by norm_num)).diff
  apply (norm_sub_le_norm_sub_add_norm_sub _ (1-z)⁻¹ _).trans
  exact add_le_add ((geometric_diff hz n).trans (by gcongr)) (by linarith)

theorem good_pair (hp : 2 ≤ p) (hH : 0 < H) (hn : 2 ≤ n) {v : Freq} {x : ℝ}
    (h : matched (speed H V) H v x) (a : ZMod m) :
    PairBound (rate p H V + (3/4:ℝ)^(n+1)) 200 (goodFactor p n H (root a) v)
      (edge p (root a) x) := by
  let c := conj (root a) * attenHalf p (bH H v)
  let t := edgeTerm p (root a) x
  have hc : ‖c‖ ≤ 3/4 := by
    simp only [c,norm_mul,RCLike.norm_conj,root_norm,one_mul]
    exact (half_bound hp h.2.re).trans (radius_le hp)
  have ht : ‖t‖ ≤ 3/4 := (edgeTerm_norm hp (root_norm a) x).le.trans (radius_le hp)
  have hu : ‖conj t‖ ≤ 3/4 := by simpa using ht
  have hb : ‖c-conj t‖ ≤ rate p H V := by
    simpa only [c,t,edgeTerm,map_mul,← attenHalf_conj,axis_conj] using
      near_half hp hH h.2 (u := conj (root a)) (by simp)
  have ha := near_half hp hH h.1 (root_norm a)
  have hd := rate_nonneg hp hH V
  have hh := baseFactor_bound hp
  refine ⟨(good_expansion hp hH hn a v).bound.trans (by norm_num),?_,?_⟩
  · apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have hw := (inv_near_bound hu (by norm_num)).trans (by norm_num : (1-(3/4:ℝ))⁻¹ ≤ 4)
    exact (add_le_add hw (mul_le_mul hh ht (norm_nonneg _) (by norm_num))).trans (by norm_num)
  · change ‖geometric n c - baseFactor p * (root a * attenHalf p (aH H v)) -
        ((1-conj t)⁻¹ - baseFactor p * t)‖ ≤ _
    rw [sub_sub_sub_comm,← mul_sub]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    apply (add_le_add (inverse_geom_dist hc hu hb n) (mul_le_mul hh ha
      (norm_nonneg _) (by norm_num))).trans
    linarith [show 0 ≤ (3/4:ℝ)^(n+1) by positivity]



theorem matched_bound (hp : 2 ≤ p) (hH : 0 < H) (hn : 2 ≤ n)
    (m q : ℕ) [NeZero m] (σ : Equiv.Perm (Fin k)) (V : Box k) :
    ‖correction m q p n H (chart H σ V) - 1‖ ≤ variation k *
      (rate p H V + (3/4:ℝ)^(n+1)) := by
  have hd : rate p H V / p ≤ rate p H V + (3/4:ℝ)^(n+1) :=
    (div_le_self (rate_nonneg hp hH V) (by exact_mod_cast (show 1 ≤ p by omega))).trans
      (le_add_of_nonneg_right (by positivity))
  by_cases hq : p ∣ q
  · exact (bad_bound hp hq hH m n σ V).trans (mul_le_mul_of_nonneg_left hd (variation_pos k).le)
  apply correction_bound hp hH hd
  intro x i
  simp only [factor,ite_eq_right hq]
  obtain ⟨ha,hb⟩ := matched_indices hH V i
  have he := (good_pair hp hH hn ha x).mul (good_pair hp hH hn hb x).conjugate
  rw [edge_identity hp (root_norm x)] at he
  exact he

theorem rate_limit (hp : 2 ≤ p) (V : Box k) :
    Tendsto (fun H : ℝ => rate p H V) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (a := 80 * volumeSize V * Real.log p) tendsto_id)
  · filter_upwards [eventually_gt_atTop 0] with H hH using rate_nonneg hp hH V
  · exact Eventually.of_forall (fun H => rate_upper p H V)

theorem matched_limit {l : Filter ι} {h : ι → ℝ} {M N Q : ι → ℕ} [∀ i, NeZero (M i)]
    (hp : 2 ≤ p) (hh : Tendsto h l atTop) (hn : Tendsto N l atTop)
    (σ : Equiv.Perm (Fin k)) (V : Box k) :
    Tendsto (fun i => correction (M i) (Q i) p (N i) (h i) (chart (h i) σ V)) l (𝓝 1) := by
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).comp (show Tendsto (fun i => N i + 1) l atTop from tendsto_atTop_mono (fun _ => Nat.le_succ _) hn)
  have he := (((rate_limit hp V).comp hh).add hu).const_mul (variation k)
  rw [add_zero,mul_zero] at he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ he
  filter_upwards [hh.eventually (eventually_gt_atTop 0),hn.eventually (eventually_ge_atTop 2)]
    with i hi hi' using matched_bound hp hi hi' (M i) (Q i) σ V

end Gaussian

end
end PrimeVariance
