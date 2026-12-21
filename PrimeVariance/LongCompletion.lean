module

public import PrimeVariance.FrequencySieve
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier completion on long translated intervals -/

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
variable {h b₁ b₂ l₁ l₂ r₁ r₂ : ℕ}

open Vaughan

open ZMod DirichletCharacter

variable [NeZero q]

def blockFT (a m : ℕ) (k : ZMod q) : ℂ :=
  ∑ i ∈ Ioc 0 m, stdAddChar k ^ (a+i)

theorem blockFT_norm (a m : ℕ) (k : ZMod q) :
    ‖blockFT a m k‖ = ‖∑ i ∈ Ioc 0 m, stdAddChar k ^ i‖ := by
  simp only [blockFT,pow_add,← mul_sum,norm_mul,norm_pow,AddChar.norm_apply,one_pow,one_mul]

theorem blockFT_le (a m : ℕ) (k : ZMod q) :
    ‖blockFT a m k‖ ≤ (m:ℝ) := by
  rw [blockFT_norm]
  exact (norm_sum_le _ _).trans_eq (by simp [norm_pow,AddChar.norm_apply])

theorem blockFT_decay (a m : ℕ) {k : ZMod q} (hk : k ≠ 0) (hl : n ≤ k.val)
    (hu : n ≤ (-k).val) : (n:ℝ)*‖blockFT a m k‖ ≤ q := by
  have : NeZero k := ⟨hk⟩
  have h₁ : (0:ℝ) < k.val := Nat.cast_pos.mpr (val_pos.mpr hk)
  have h₂ : (0:ℝ) < (-k).val := Nat.cast_pos.mpr (val_pos.mpr (neg_ne_zero.mpr hk))
  have he := norm_sum_stdAddChar_pow_le hk m
  rw [← val_neg_of_ne_zero] at he
  rw [blockFT_norm]
  refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_
  have hi : (n:ℝ)*(k.val:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ h₁,one_mul]
    exact Nat.cast_le.mpr hl
  have hj : (n:ℝ)*((-k).val:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ h₂,one_mul]
    exact Nat.cast_le.mpr hu
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hi hj) (Nat.cast_nonneg (α := ℝ) q)]

theorem completed (hχ : χ.IsPrimitive) (hq : q ≠ 1) (a m : ℕ) :
    (∑ i ∈ Ioc 0 m, χ (a+i)) =
    (q:ℂ)⁻¹ * gaussSum χ stdAddChar *
      ∑ k ∈ (univ : Finset (ZMod q)).erase 0, blockFT a m k * χ⁻¹ (-k) := by
  have he : (∑ i ∈ Ioc 0 m, χ (a+i)) = (q:ℂ)⁻¹ *
      ∑ k : ZMod q, blockFT a m k * (χ⁻¹ (-k) * gaussSum χ stdAddChar) := by
    conv_lhs => rw [← dft.symm_apply_apply χ]
    simp_rw [← Nat.cast_add,invDFT_apply,← nsmul_eq_mul',AddChar.map_nsmul_eq_pow,← smul_sum,
      sum_comm (s := Ioc 0 m),← sum_smul,hχ.fourierTransform_eq_inv_mul_gaussSum,smul_eq_mul]
    rfl
  rw [he,← sum_erase _ (a := 0) (by simp [map_zero' χ⁻¹ hq]),mul_assoc]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem half_frequency (hb : Bounds X K) (hk : 4 ≤ K) (hq : 2*(q:ℝ) ≤ X)
    (ht : q ≤ m^2) {F : Finset (ZMod q)}
    (hs : ∀ k ∈ F, k ≠ 0) (g : ZMod q → ℂ)
    (hf : ∀ k ∈ F, ‖g k‖ ≤ m ∧ (k.val:ℝ)*‖g k‖ ≤ q) :
    ∑ χ ∈ primitive q, ‖∑ k ∈ F, g k * χ⁻¹ k‖^4 ≤ 512*K^9*q^3*m^2 := by
  have hu : Within (F.image ZMod.val) q := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    exact ⟨val_pos.mpr (hs k hk),Nat.cast_le.mpr k.val_lt.le⟩
  have hh (n : ℕ) (hn : n ∈ F.image ZMod.val) : ‖g n‖ ≤ m ∧ (n:ℝ)*‖g n‖ ≤ q := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    simpa using hf k hk
  have he := frequency hb hk hu hq (by exact_mod_cast ht : (q:ℝ) ≤ (m:ℝ)^2)
    (by positivity) (f := fun n => g n) hh
  simpa only [sum_image (val_injective q).injOn,natCast_zmod_val] using he


theorem combined_frequency (hb : Bounds X K) (hk : 4 ≤ K) (hq : 2*(q:ℝ) ≤ X)
    (ht : q ≤ m^2) (a : ℕ) :
    ∑ χ ∈ primitive q, ‖∑ k ∈ (univ : Finset (ZMod q)).erase 0,
      blockFT a m k * χ⁻¹ (-k)‖^4 ≤ 8192*K^9*q^3*m^2 := by
  let R := (univ : Finset (ZMod q)).erase 0
  let p := fun k : ZMod q => k.val ≤ (-k).val
  let F := R.filter p
  let G := R.filter fun k => ¬p k
  let B : ℝ := 512*K^9*q^3*m^2
  have h₁ : ∑ χ ∈ primitive q, ‖∑ k ∈ F, blockFT a m k * χ⁻¹ (-k)‖^4 ≤ B := by
    have hu (k : ZMod q) (hk : k ∈ F) := ne_of_mem_erase (mem_filter.mp hk).1
    have hf := half_frequency hb hk hq ht hu (blockFT a m) fun k hi =>
      ⟨blockFT_le a m k,blockFT_decay a m (hu k hi) le_rfl (mem_filter.mp hi).2⟩
    refine le_trans (sum_le_sum fun χ _ => ?_) hf
    have he : ∑ k ∈ F, blockFT a m k * χ⁻¹ (-k) =
        χ⁻¹ (-1) * ∑ k ∈ F, blockFT a m k * χ⁻¹ k := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [mul_left_comm,← map_mul,neg_one_mul]
    rw [he,norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (χ⁻¹.norm_le_one _)) _
  have h₂ : ∑ χ ∈ primitive q, ‖∑ k ∈ G, blockFT a m k * χ⁻¹ (-k)‖^4 ≤ B := by
    have hu (k : ZMod q) (hk : k ∈ G.image Neg.neg) : k ≠ 0 := by
      obtain ⟨k,hi,rfl⟩ := mem_image.mp hk
      exact neg_ne_zero.mpr (ne_of_mem_erase (mem_filter.mp hi).1)
    have hv (k : ZMod q) (hi : k ∈ G.image Neg.neg) :
        ‖blockFT a m (-k)‖ ≤ m ∧ (k.val:ℝ)*‖blockFT a m (-k)‖ ≤ q := by
      obtain ⟨k,hi0,rfl⟩ := mem_image.mp hi
      rw [neg_neg]
      exact ⟨blockFT_le a m k,blockFT_decay a m (ne_of_mem_erase (mem_filter.mp hi0).1)
        (le_of_not_ge (show ¬k.val ≤ (-k).val from (mem_filter.mp hi0).2)) le_rfl⟩
    simpa only [sum_image neg_injective.injOn,neg_neg] using
      half_frequency hb hk hq ht hu (fun k => blockFT a m (-k)) hv
  have he (χ : DC q) : (∑ k ∈ R, blockFT a m k * χ⁻¹ (-k)) =
      (∑ k ∈ F, blockFT a m k * χ⁻¹ (-k)) + ∑ k ∈ G, blockFT a m k * χ⁻¹ (-k) :=
    (sum_filter_add_sum_filter_not R p _).symm
  change ∑ χ ∈ primitive q, ‖∑ k ∈ R, blockFT a m k * χ⁻¹ (-k)‖^4 ≤ _
  simp_rw [he]
  exact (power_add _ _ h₁ h₂).trans_eq (by unfold B; ring)

/-- Completion uses the character at the original modulus. -/
theorem long_fourth (hb : Bounds X K) (hk : 4 ≤ K) (hq : 2*(q:ℝ) ≤ X)
    (hq' : q ≠ 1) (ht : q ≤ m^2) (a : ℕ) :
    ∑ χ ∈ primitive q, ‖∑ i ∈ Ioc 0 m, χ (a+i)‖^4 ≤ 8192*K^9*q*m^2 := by
  have hq₀ : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos _)
  have he := mul_le_mul_of_nonneg_left (combined_frequency hb hk hq ht a)
    (by positivity : 0 ≤ ((q:ℝ)⁻¹ * √q)^4)
  rw [mul_sum] at he
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · refine sum_congr rfl fun χ hχ => ?_
    have hp : χ.IsPrimitive := (mem_primitive χ).mp hχ
    rw [completed hp hq',norm_mul,norm_mul,norm_inv,Complex.norm_natCast,
      norm_gaussSum_stdAddChar hp,mul_pow]
  · have hs : (√(q:ℝ))^4 = (q:ℝ)^2 := by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hq₀.le]
    rw [mul_pow,hs]
    field_simp


/-- Fourth moment on a translated interval of arbitrary length. -/
theorem shifted_fourth (hb : Bounds X K) (hk : 4 ≤ K) (hq : 2*(q:ℝ) ≤ X)
    (hq' : q ≠ 1) (a m : ℕ) :
    ∑ χ ∈ primitive q, ‖∑ i ∈ Ioc 0 m, χ (a+i)‖^4 ≤ 8192*K^9*q*m^2 := by
  rcases le_total q (m^2) with ht|ht
  · exact long_fourth hb hk hq hq' ht a
  have hm : (m:ℝ) ≤ X := by
    have hu : m ≤ q := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans ht
    linarith [show (m:ℝ) ≤ q from Nat.cast_le.mpr hu]
  have he := short_fourth hb ht hm (f := fun _ => 1) (by simp) a
  simp only [one_mul] at he
  refine he.trans ?_
  have hK := hb.one
  gcongr <;> norm_num

def Solid (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k, i ≤ k → k ≤ j → k ∈ s

omit [NeZero q] in
theorem Solid.init (hs : Solid s) (n : ℕ) : Solid (s.filter (· ≤ n)) := by
  intro i hi j hj k hil hlj
  exact mem_filter.mpr ⟨hs i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 k hil hlj,
    hlj.trans (mem_filter.mp hj).2⟩

omit [NeZero q] in
theorem Solid.range_eq (hs : Solid s) (hp : ∀ i ∈ s, 0 < i) :
    ∃ a : ℕ, s = Ioc a (a+s.card) := by
  by_cases hn : s.Nonempty
  swap
  · exact ⟨0,by simp [not_nonempty_iff_eq_empty.mp hn]⟩
  let a := s.min' hn - 1
  let b := s.max' hn
  have hm := min'_mem s hn
  have hM := max'_mem s hn
  have hp₀ := hp _ hm
  have hu : s.min' hn ≤ b := min'_le s _ hM
  have he : s = Ioc a b := by
    ext i
    rw [mem_Ioc]
    have hi : a < i ↔ s.min' hn ≤ i := by unfold a; omega
    rw [hi]
    exact ⟨fun h => ⟨min'_le _ _ h,le_max' _ _ h⟩,fun h => hs _ hm _ hM i h.1 h.2⟩
  have hc : s.card = b-a := by rw [he,Nat.card_Ioc]
  exact ⟨a,by rw [hc,Nat.add_sub_of_le (le_trans (Nat.sub_le _ _) hu),← he]⟩

theorem solid_fourth (hb : Bounds X K) (hk : 4 ≤ K) (hq : 2*(q:ℝ) ≤ X)
    (hq' : q ≠ 1) (hs : Solid s) (hp : ∀ n ∈ s, 0 < n) :
    ∑ χ ∈ primitive q, ‖∑ i ∈ s, χ i‖^4 ≤ 8192*K^9*q*s.card^2 := by
  obtain ⟨a,ha⟩ := hs.range_eq hp
  have mem (i : ℕ) : i ∈ s ↔ a < i ∧ i ≤ a+s.card := by conv_lhs => rw [ha,mem_Ioc]
  have he (χ : DC q) : ∑ i ∈ s, χ i = ∑ i ∈ Ioc 0 s.card, χ (a+i) := by
    symm
    refine sum_nbij' (a+·) (·-a) ?_ ?_ ?_ ?_ (fun _ _ => by rw [Nat.cast_add])
    all_goals simp only [mem,mem_Ioc]; intros; omega
  simp_rw [he]
  exact shifted_fourth hb hk hq hq' a _

end Sift

end
end PrimeVariance
