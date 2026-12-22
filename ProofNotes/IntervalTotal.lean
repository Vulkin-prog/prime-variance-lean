module

public import ProofNotes.IntervalLarge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sum over conductors in the enlarged band -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology ComplexConjugate
noncomputable section
namespace PrimeVariance.IntervalPair
@[expose] public section

open Mixed Vaughan Sift Height
open scoped Moebius SchwartzMap FourierTransform
variable {ι κ : Type*} {F : Finset ι} {G₀ : Finset κ}
variable {X Y Z K R T N M S D A B C P P₀ L H U G V W₀ E Δ z x y u v δ ε θ ν : ℝ}
variable {q a d e i j k l m n p r t₀ u₀ h₀ J : ℕ} {s I : Finset ℕ}
variable {f b : ℕ → ℂ} {F₀ : ℝ → ℂ} {Φ W : 𝓢(ℝ,ℂ)} {c σ : Sign}
variable {ω : ι → ℕ → ℂ} {w : ι → ℝ} {a₁ a₂ a₃ : ι → ℂ}
variable {G₁ G₂ G₃ : List Factor} {p₁ p₂ p₃ : Factor}
variable {A₀ B₀ C₀ : ArithmeticFunction ℝ}
open Smooth Paired Exc Translate
variable {χ : DC q} {t₁ o N₀ s₀ l₀ v₀ p₀ : ℕ} {k₀ : ℤ} {φ ψ : ℝ → ℂ}
variable {η ξ ρ α β γ : ℝ}
open MeasureTheory

section
variable (h : WideStrip X Z N Y K R P₀ P A Δ r I b f Φ)
    (bl : Block (2*X) K P₀ P r e u₀ a (stripSet c X Z r) (translate Φ X Z) I b)
include h bl

omit bl in
theorem WideStrip.card (c : Sign) : ((stripSet c X Z r).card:ℝ) ≤ 6*Y*Δ := by
  apply (strip_window h.rpos h.rle _ _).card.trans_eq
  rw [h.area]
  ring

omit bl in
theorem WideStrip.small_cost (hc : 0 ≤ C) (hcu : C ≤ 4*R^2) :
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

theorem WideStrip.dyadic_bound (hd : (e:ℝ) ≤ Δ) (hs : Band s S a e) (hu : S ≤ P) :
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
  have hh : R^2 ≤ Z := by
    have hx := h.xpos
    have h₁ := one_le_pow₀ (hs.lower.trans hu) (n:=2)
    have h₂ : N ≤ X := (le_mul_of_one_le_left h.room.modulus.le h.shift).trans
      (h.ratio.le.trans h.top)
    apply le_of_mul_le_mul_left _ hx
    calc
      _ ≤ X * P^2 * R^2 := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hx.le h₁) (sq_nonneg _)
      _ ≤ Z*N := h.room.gap
      _ ≤ Z*X := by gcongr
      _ = _ := mul_comm _ _
  have hg := short_grid h.length h.top
  have hc := hg.card
  rw [one_mul] at hc
  have hA (n : ℕ) (hn : n ∈ interval X Z) : ‖mangoldtWeight f n‖ ≤ K^2 := by
    obtain ⟨hl,hu'⟩ := hg.within n (by rwa [one_mul])
    rw [mangoldt_norm,sq]
    exact mul_le_mul (h.control.vonMangoldt_le hl hu')
      (h.samples.sup n hn) (norm_nonneg _) hk.le
  refine (small_dyad bl hZ.le (by linarith [h.top]) hc hs
    (hse.trans hh) hA c).trans ?_
  have hK := pow_le_pow_right₀ h.control.one (by decide : 10 ≤ 189)
  calc
    _ ≤ (2*R^2) * (6*Y*Δ * (5*Z*K^10/(Y*R^3))) := by gcongr
    _ = 60*K^10*Z*Δ/R := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

theorem WideStrip.principal_bound :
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

theorem WideStrip.combined (hd : (e:ℝ) ≤ Δ) :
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
theorem WideStrip.expansion (he : 0 < e) (heT : (e:ℝ) ≤ 2*X) (hd : (e:ℝ) ≤ Δ) (c : Sign) :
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

end

end
end PrimeVariance.IntervalPair
