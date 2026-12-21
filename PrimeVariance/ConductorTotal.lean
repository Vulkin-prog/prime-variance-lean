module

public import PrimeVariance.LocalBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reassembling primitive and principal conductors -/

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
variable {l₀ v₀ p₀ u₀ t₀ s₀ N₀ : ℕ} {k₀ : ℤ}

open Exc Smooth

open Translate


def subtotal (r e u a : ℕ) (X P : ℝ) (N : ℕ) (I : Finset ℕ) (f b : ℕ → ℂ)
    (Φ : 𝓢(ℝ,ℂ)) (c : Sign) (s : Finset ℕ) :=
  ∑ i ∈ s, ∑ t ∈ partners (slice I e u) P i, amount r e u a X N f b Φ c i t

namespace Setting
variable (h : Setting T X Z Y K R P₀ P A Δ r N₀ I b f Φ)
    (bl : Block T K P₀ P r e u₀ a (shiftsBox (4*(X/r))) (translate Φ 0 X) I b)
include h bl

omit bl in
theorem card : ((shiftsBox (4*(X/r))).card:ℝ) ≤ 8*Y*Δ := by
  have hh := h.hpos
  apply (box_card (by positivity)).trans_eq
  rw [h.area]
  ring

omit bl in
theorem small_cost (hc : 0 ≤ C) (hcu : C ≤ 4*R^12) :
    (∑ n ∈ Icc 1 N₀, ‖mangoldtWeight f n‖) * (shiftsBox (4*(X/r))).card *
      (K^7*C/P₀) ≤ 32*K^23*T*Δ/R := by
  have hh := h.control.pos
  have hh' := h.control.scale
  have hd := h.dpos
  have hr := h.rpos
  have hy := h.ypos
  have hp := h.p₀pos
  have hn := h.card
  have hm := h.mass
  have hK := pow_le_pow_right₀ h.control.one (by decide : 9 ≤ 23)
  have he := h.gap
  have hv : Y*R^13 ≤ P₀ := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ h.unit (by decide : 13 ≤ 16)) hy.le).trans he
  calc
    _ ≤ T*K^2 * (8*Y*Δ) * (K^7*(4*R^12)/(Y*R^13)) := by gcongr
    _ = 32*K^9*T*Δ/R := by field_simp; ring
    _ ≤ _ := by gcongr

theorem dyadic_bound (hd : (e:ℝ) ≤ Δ) (hs : Band s S a e) (hu : S ≤ P)
    (hend : Y*S^2*R^12 ≤ T) (c : Sign) :
    ‖subtotal r e u₀ a X P N₀ I f b Φ c s‖ ≤ 32*K^23*T*Δ/R := by
  by_cases hz : R^2 ≤ S ∨ R^8 ≤ Δ
  · have := h.control.pos
    have := h.control.scale
    have := h.dpos
    have := h.rpos
    exact (h.large_band bl hd hs hu hend hz c).trans (by gcongr; norm_num)
  push Not at hz
  have hS := zero_le_one.trans hs.lower
  have he := hd.trans hz.2.le
  have hi : Within s (2*S) :=
    fun i hi => ⟨by exact_mod_cast (hs.lower.trans (hs.bounds i hi).1),(hs.bounds i hi).2⟩
  apply (bl.small c _ _ (by positivity) hi).trans
  rw [mul_assoc (K^7)]
  refine h.small_cost (by positivity) ?_
  calc
    _ ≤ R^8*(2*R^2)^2 := by gcongr; exact hz.1.le
    _ = 4*R^12 := by ring

theorem principal_bound (c : Sign) :
    ‖subtotal r e u₀ a X P N₀ I f b Φ c ((initial P).filter fun i => i*a = 1)‖ ≤
      32*K^23*T*Δ/R := by
  unfold subtotal
  have := h.control.pos
  have := h.control.scale
  have := h.dpos
  have := h.rpos
  by_cases hh : ∃ i ∈ initial P, i*a = 1
  · obtain ⟨i,hi,hh⟩ := hh
    have hi₁ := Nat.eq_one_of_dvd_one (show i ∣ 1 from hh ▸ dvd_mul_right i a)
    subst i
    rw [one_mul] at hh
    subst a
    have he : (initial P).filter (fun i => i*1 = 1) = {1} := by
      ext i
      simp only [mem_filter,mul_one,mem_singleton,and_iff_right_iff_imp]
      exact fun he => he.symm ▸ hi
    rw [he,sum_singleton]
    apply (bl.principal rfl c _ _).trans
    have hv : (1:ℝ) ≤ 4*R^12 := by linarith [one_le_pow₀ (n := 12) h.unit]
    simpa only [mul_one] using h.small_cost zero_le_one hv
  · rw [filter_eq_empty_iff.mpr (fun i hi hia => hh ⟨i,hi,hia⟩), sum_empty, norm_zero]
    positivity

end Setting


namespace Setting
variable (h : Setting T X Z Y K R P₀ P A Δ r N₀ I b f Φ)
    (bl : Block T K P₀ P r e u₀ a (shiftsBox (4*(X/r))) (translate Φ 0 X) I b)
include h bl

theorem combined (hend : Y*P^2*R^12 ≤ T) (hd : (e:ℝ) ≤ Δ) (c : Sign) :
    ‖subtotal r e u₀ a X P N₀ I f b Φ c (initial P)‖ ≤ 32*K^25*T*Δ/R := by
  let F := (initial P).filter fun i => ¬ i*a = 1
  let G := fun i => ∑ t ∈ partners (slice I e u₀) P i, amount r e u₀ a X N₀ f b Φ c i t
  have hp : Within F P := fun i hi => within_initial _ _ (mem_filter.mp hi).1
  have ht : Within F T := fun i hi => ⟨(hp i hi).1,(hp i hi).2.trans h.upper⟩
  have hk := h.allowance.large
  have hr := h.rpos
  have hT := h.control.scale
  have hΔ := h.dpos
  let C := 32*K^23*T*Δ/R
  have hc : 0 ≤ C := by unfold C; positivity
  have hband (j : ℕ) : ‖∑ i ∈ dyad F j, G i‖ ≤ C := by
    rcases (dyad F j).eq_empty_or_nonempty with h₀|h₀
    · rwa [h₀,sum_empty,norm_zero]
    have hi := dyad_range hp j
    have hu := hi.upper (dyad_within hp j) h₀
    have hs : Band (dyad F j) (2^j) a e := ⟨one_le_pow₀ (by norm_num),
      Nat.dvd_of_mem_divisors bl.factor_mem,fun i hh => (hi i hh).2,
      fun i hh => (mem_filter.mp (mem_filter.mp hh).1).2⟩
    have := h.ypos
    have := h.rpos
    exact h.dyadic_bound bl hd hs hu ((by gcongr : Y*(2^j)^2*R^12 ≤ Y*P^2*R^12).trans hend) c
  have he : ∑ i ∈ F, G i = ∑ j ∈ Finset.range (depth T), ∑ i ∈ dyad F j, G i :=
    (sum_fiberwise_of_maps_to (fun i hi => depth_index ht hi) _).symm
  have hu : ‖∑ i ∈ F, G i‖ ≤ (depth T:ℝ)*C := by
    rw [he]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => hband j)).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
  change ‖∑ i ∈ initial P, G i‖ ≤ _
  rw [← sum_filter_add_sum_filter_not (s := initial P) (fun i => i*a = 1)]
  refine (norm_add_le _ _).trans ((add_le_add (h.principal_bound bl c) hu).trans ?_)
  have hv := depth_le h.control.scale (by linarith : 4 ≤ K) h.control.log
  have hv' := mul_le_mul_of_nonneg_right hv hc
  change C + (depth T:ℝ)*C ≤ _
  refine (le_trans (le_of_eq (by ring : C + (depth T:ℝ)*C = ((depth T:ℝ)+1)*C)) hv').trans_eq ?_
  unfold C
  ring

omit bl in
theorem expansion (hend : Y*P^2*R^12 ≤ T) (he : 0 < e) (heT : (e:ℝ) ≤ T) (hd : (e:ℝ) ≤ Δ) (c : Sign) :
    ‖expandCells r e (shiftsBox (4*(X/r))) c (Icc 1 N₀) (mangoldtWeight f) (translate Φ 0 X) I b‖ ≤
      Δ * (32*K^27*T/R) := by
  have hK := h.control.pos
  have hT := h.control.scale
  have hΔ := h.dpos
  have hr := h.rpos
  have heu := h.control.small he heT
  have hloc : ((locals e).card : ℝ) ≤ K :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans heu
  have : NeZero e := ⟨he.ne'⟩
  rw [expanded r _ c _ _ _ h.support]
  apply le_trans (b := ∑ _u ∈ locals e, ∑ _a ∈ e.divisors, 32*K^25*T*Δ/R)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun u hu =>
      (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_))
    exact h.combined (u₀ := u) (a := a)
      ⟨h.control,h.support,h.p₀pos,h.upper,heT,hu,ha,h.range,h.smooth⟩ hend hd c
  · rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hloc heu (by positivity) hK.le)
      (by positivity)).trans_eq (by ring)

end Setting

end Vaughan

end
end PrimeVariance
