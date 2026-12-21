module

public import PrimeVariance.StripLarge
public import PrimeVariance.ResidueMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The principal and small terms and the complete sum over conductors -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section


namespace Height

open Mixed
open scoped Real SchwartzMap FourierTransform Topology

variable {ι κ : Type*} {F : Finset ι} {G : Finset κ} {s t u v I : Finset ℕ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G₀ V δ ε η ξ θ β a₀ b₀ x y z : ℝ}
variable {d q r e a n m j k p i l o J b₁ b₂ l₁ l₂ r₁ r₂ : ℕ} {χ : DC q} {σ c : Sign}
variable {f g b : ℕ → ℂ} {ω : ι → ℕ → ℂ} {w : ι → ℝ} {Λ₀ : ℕ → ℝ}
variable {W Φ : 𝓢(ℝ, ℂ)} {φ ψ : ℝ → ℂ}
variable {A₀ B₀ C₀ D₀ : ArithmeticFunction ℝ}
variable {E Δ : ℝ} {v₁ τ ρ ν ℓ₀ α : ℝ} {w₁ w₂ : ι → ℂ}
variable {W₀ : ℝ} {a₁ a₂ a₃ : ι → ℂ} {t₀ i₀ j₀ : ℤ}

open MeasureTheory

open Vaughan Smooth
variable {l₀ v₀ p₀ u₀ s₀ N₀ t₁ : ℕ} {k₀ : ℤ} {U₀ : Finset ℤ}

open Exc Translate

def stripTotal (r e u a : ℕ) (X Z P : ℝ) (I : Finset ℕ) (f b : ℕ → ℂ)
    (Φ : 𝓢(ℝ,ℂ)) (c : Sign) (s : Finset ℕ) :=
  ∑ i ∈ s, ∑ t ∈ partners (slice I e u) P i, shortAmount r e u a X Z f b Φ c i t


namespace Strip
variable (h : Strip X Z Y K R P₀ P A Δ r I b f Φ)
    (bl : Block (2*X) K P₀ P r e u₀ a (stripSet c X Z r) (translate Φ X Z) I b)
include h bl

omit bl in
theorem card (c : Sign) : ((stripSet c X Z r).card:ℝ) ≤ 6*Y*Δ := by
  apply (strip_window h.rpos h.rle _ _).card.trans_eq
  rw [h.area]
  ring

omit bl in
theorem small_cost (hc : 0 ≤ C) (hcu : C ≤ 4*R^2) :
    (∑ n ∈ interval X Z, ‖mangoldtWeight f n‖) * (stripSet c X Z r).card *
      (K^7*C/P₀) ≤ 72*K^189*Z*Δ/R := by
  have hh := h.control.pos
  have hh' := h.zpos
  have hd := h.dpos
  have hr := h.Rpos
  have hy := h.ypos
  have hp := h.p₀pos
  have hn := h.card c
  have hm := h.mass
  have hK := pow_le_pow_right₀ h.control.one (by decide : 9 ≤ 189)
  have hv := h.gap
  calc
    _ ≤ 3*Z*K^2 * (6*Y*Δ) * (K^7*(4*R^2)/(Y*R^3)) := by gcongr
    _ = 72*K^9*Z*Δ/R := by field_simp; ring
    _ ≤ _ := by gcongr

theorem dyadic_bound (hd : (e:ℝ) ≤ Δ) (hs : Band s S a e) (hu : S ≤ P) :
    ‖stripTotal r e u₀ a X Z P I f b Φ c s‖ ≤ 72*K^189*Z*Δ/R := by
  by_cases hz : R^2 ≤ S*e
  · have := h.control.pos
    have := h.zpos
    have := h.dpos
    have := h.Rpos
    exact (h.large_band bl hd hs hu hz).trans (by gcongr; norm_num)
  have hk := h.control.pos
  have hr := h.Rpos
  have hy := h.ypos
  have hZ := h.zpos
  have hΔ := h.dpos
  have he : 1 ≤ (e:ℝ) := by exact_mod_cast bl.epos
  have hs₀ := zero_le_one.trans hs.lower
  have hp := h.p₀pos
  have hv := h.gap
  have hn := h.card c
  have hse := (not_le.mp hz).le
  have hsu := (le_mul_of_one_le_right hs₀ he).trans hse
  have hh : R^3 ≤ Z := by
    have ht : 1 ≤ shortThreshold X Z :=
      (Real.one_le_rpow (by linarith [h.height] : 1 ≤ X) (by norm_num : (0:ℝ) ≤ 3/5)).trans
        (le_max_left _ _)
    exact (le_mul_of_one_le_left (by positivity) (hs.lower.trans hu)).trans
      (h.room.trans (div_le_self hZ.le ht))
  have hg := short_grid h.length h.top
  have hc := hg.card
  rw [one_mul] at hc
  have hA (n : ℕ) (hn : n ∈ interval X Z) : ‖mangoldtWeight f n‖ ≤ K^2 := by
    obtain ⟨hl,hu'⟩ := hg.within n (by rwa [one_mul])
    rw [mangoldt_norm,sq]
    exact mul_le_mul (h.control.vonMangoldt_le hl hu')
      (h.samples.sup n hn) (norm_nonneg _) hk.le
  refine (small_dyad bl hZ.le (by linarith [h.top]) hc hs
    (hse.trans ((pow_le_pow_right₀ h.unit (by decide : 2 ≤ 3)).trans hh)) hA c).trans ?_
  have hK := pow_le_pow_right₀ h.control.one (by decide : 10 ≤ 189)
  calc
    _ ≤ (2*R^2) * (6*Y*Δ * (5*Z*K^10/(Y*R^3))) := by gcongr
    _ = 60*K^10*Z*Δ/R := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

theorem principal_bound :
    ‖stripTotal r e u₀ a X Z P I f b Φ c ((initial P).filter fun i => i*a = 1)‖ ≤
      72*K^189*Z*Δ/R := by
  unfold stripTotal
  have := h.control.pos
  have := h.zpos
  have := h.dpos
  have := h.Rpos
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
    have hv : (1:ℝ) ≤ 4*R^2 := by linarith [one_le_pow₀ (n := 2) h.unit]
    simpa only [mul_one] using h.small_cost (c := c) zero_le_one hv
  · rw [filter_eq_empty_iff.mpr (fun i hi hia => hh ⟨i,hi,hia⟩), sum_empty, norm_zero]
    positivity


theorem combined (hd : (e:ℝ) ≤ Δ) :
    ‖stripTotal r e u₀ a X Z P I f b Φ c (initial P)‖ ≤ 72*K^191*Z*Δ/R := by
  let F := (initial P).filter fun i => ¬ i*a = 1
  let G := fun i => ∑ t ∈ partners (slice I e u₀) P i, shortAmount r e u₀ a X Z f b Φ c i t
  have hp : Within F P := fun i hi => within_initial _ _ (mem_filter.mp hi).1
  have ht : Within F (2*X) := fun i hi => ⟨(hp i hi).1,(hp i hi).2.trans h.upper⟩
  have hk := h.allowance.large
  have hr := h.Rpos
  have hT := h.zpos
  have hΔ := h.dpos
  let C := 72*K^189*Z*Δ/R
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
    have := h.Rpos
    exact h.dyadic_bound bl hd hs hu
  have he : ∑ i ∈ F, G i = ∑ j ∈ Finset.range (depth (2*X)), ∑ i ∈ dyad F j, G i :=
    (sum_fiberwise_of_maps_to (fun i hi => depth_index ht hi) _).symm
  have hu : ‖∑ i ∈ F, G i‖ ≤ (depth (2*X):ℝ)*C := by
    rw [he]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => hband j)).trans_eq ?_)
    rw [sum_const,card_range,nsmul_eq_mul]
  change ‖∑ i ∈ initial P, G i‖ ≤ _
  rw [← sum_filter_add_sum_filter_not (s := initial P) (fun i => i*a = 1)]
  refine (norm_add_le _ _).trans ((add_le_add (h.principal_bound bl) hu).trans ?_)
  have hv := depth_le h.control.scale (by linarith : 4 ≤ K) h.control.log
  have hv' := mul_le_mul_of_nonneg_right hv hc
  change C + (depth (2*X):ℝ)*C ≤ _
  refine (le_trans (le_of_eq (by ring : C + (depth (2*X):ℝ)*C = ((depth (2*X):ℝ)+1)*C)) hv').trans_eq ?_
  unfold C
  ring

omit bl in
theorem expansion (he : 0 < e) (heT : (e:ℝ) ≤ 2*X) (hd : (e:ℝ) ≤ Δ) (c : Sign) :
    ‖expandCells r e (stripSet c X Z r) c (interval X Z) (mangoldtWeight f) (translate Φ X Z) I b‖ ≤
      Δ * (72*K^193*Z/R) := by
  have hK := h.control.pos
  have hT := h.zpos
  have hΔ := h.dpos
  have hr := h.Rpos
  have heu := h.control.small he heT
  have hloc : ((locals e).card : ℝ) ≤ K :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans heu
  have : NeZero e := ⟨he.ne'⟩
  rw [expanded r _ c _ _ _ h.support]
  apply le_trans (b := ∑ _u ∈ locals e, ∑ _a ∈ e.divisors, 72*K^191*Z*Δ/R)
  · refine (norm_sum_le _ _).trans (sum_le_sum fun u hu =>
      (norm_sum_le _ _).trans (sum_le_sum fun a ha => ?_))
    exact h.combined (u₀ := u) (a := a)
      ⟨h.control,h.support,h.p₀pos,h.upper,heT,hu,ha,h.range c,h.smooth⟩ hd
  · rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hloc heu (by positivity) hK.le)
      (by positivity)).trans_eq (by ring)

end Strip

end Height


end
end PrimeVariance
