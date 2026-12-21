module

public import PrimeVariance.DirectMixed
public import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The ordinary prime number theorem for the signal -/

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

variable {F₀ : ℝ → ℂ}

theorem psi_error (n : ℕ) :
    ‖∑ j ∈ Icc 1 n, ((Λ j : ℂ)-1)‖ = |Chebyshev.psi n - n| := by
  have he : Icc 0 n = insert 0 (Icc 1 n) := by ext; simp; omega
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast,he,sum_insert (by simp)]
  simp only [ArithmeticFunction.map_zero,zero_add,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,
    Nat.add_sub_cancel,mul_one,← Complex.ofReal_sum]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem prime_mass (he : 0 < ε) : ∀ᶠ X : ℝ in atTop, PrimeMass (2*X) (ε*X) := by
  have hp := Chebyshev.tendsto_psi_div_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hp) (ε/2) (by positivity))
  let C := ∑ j ∈ Icc 1 N, ‖(Λ j : ℂ)-1‖
  filter_upwards [eventually_ge_atTop (C/ε)] with X hx j hj
  rcases le_or_gt j N with h|h
  · have hh : C ≤ ε*X := by rw [mul_comm]; exact (div_le_iff₀ he).mp hx
    refine (norm_sum_le _ _).trans (le_trans ?_ hh)
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) (fun _ _ _ => norm_nonneg _)
  · have hj₀ : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
    have h₀ : dist (Chebyshev.psi j / j) 1 < ε/2 := hN j h.le
    rw [Real.dist_eq,div_sub_one hj₀.ne',abs_div,abs_of_pos hj₀,div_lt_iff₀ hj₀] at h₀
    rw [psi_error]
    exact h₀.le.trans (by nlinarith)

def raw (F Φ : ℝ → ℂ) (X D : ℝ) :=
  ∑ n ∈ interval 0 (D*X), mangoldtWeight (sample (product F Φ) 0 X) n

theorem raw_limit (hl : 1 ≤ D) (hu : D ≤ 2) (hf : BoundedVariationOn F₀ (Set.Icc 0 D))
    (Φ : 𝓢(ℝ,ℂ)) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ‖raw F₀ Φ X D - X * pairingIntegral F₀ Φ D‖ ≤ ε*X := by
  let C := radius (product F₀ Φ) D
  have hc : 0 ≤ C := radius_nonneg _ _
  let η := ε/(8*(C+1))
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [prime_mass hη,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/η)] with X hp hx hx'
  have hg : Grid 0 X D (2*X) :=
    ⟨le_rfl,hx,zero_le_one.trans hl,hu,by rw [zero_add]; gcongr,by linarith⟩
  have h₁ : 1 ≤ η*X := by rw [mul_comm]; exact (div_le_iff₀ hη).mp hx'
  refine (hg.weighted hl (by positivity) hp (product_bv hf Φ)).trans ?_
  calc
    _ ≤ 4 * (η*X+η*X) * (C+1) := by
      change 4*(η*X+1)*C ≤ _
      gcongr
      linarith
    _ = _ := by unfold η; field_simp; ring


theorem raw_error (g : Gap q X X H P₀ P) (hK : 2 ≤ K) (hh : (K^35)^16 ≤ H) :
    2*P*K^2 ≤ X := by
  have hk : 1 ≤ K := by linarith
  have hp := g.Pge
  have hx : 2*K^2 ≤ H := by
    refine le_trans ?_ hh
    calc
      _ ≤ K*K^2 := by gcongr
      _ = K^3 := by ring
      _ ≤ (K^35)^16 := by rw [← pow_mul]; exact pow_le_pow_right₀ hk (by decide)
  rw [mul_comm 2, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hx (zero_le_one.trans hp)).trans (g.Ple.trans g.below)

/-- Keep the prime signal unevaluated. The estimate holds on arbitrary subsets,
including subsets depending on the modulus and on the chosen parity. -/
theorem raw_on (hl : 1 ≤ D) (hu : D ≤ 2)
    (hf : BoundedVariationOn F₀ (Set.Icc 0 D)) (hΦ : Cutoff Φ D) (hL : 0 < L) :
    ∀ᶠ X : ℝ in atTop, ∀ {q : ℕ} {H P₀ P : ℝ}, Gap q X X H P₀ P →
      X^L ≤ H → q%4 ≠ 2 → ∀ σ : Sign, ∀ I ⊆ band P₀ P,
      ‖average q σ (fun χ => primeSum F₀ 0 X D χ * conj (testSum I sharp Φ 0 X χ)) -
        (bandMass I : ℂ) * raw F₀ Φ X D‖ ≤ 2*X := by
  let δ := L/560
  have hd : 0 < δ := by unfold δ; positivity
  have hΦ' : Cutoff Φ 2 := fun t ht => ⟨(hΦ _ ht).1,(hΦ _ ht).2.trans hu⟩
  filter_upwards [direct_pairing hl hu hf hΦ' hd,bounds_twice hd,large_range hd,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (radius (product F₀ Φ) D)),
    eventually_ge_atTop (1:ℝ)] with X he hk hm hr hx q H P₀ P g ha h4 σ I hI
  have hx' := g.Xpos
  have h₁ := hm g.q_large g.below h4 σ
  have hs₀ := g.sharp hk
  have hs : Support I sharp P₀ P (X^δ) :=
    ⟨fun l hl => hs₀.sqfree l (hI hl), fun l hl => hs₀.lower l (hI hl),
      fun l hl => hs₀.upper l (hI hl), fun l hl => hs₀.coeff l (hI hl)⟩
  have hh : ((X^δ)^35)^16 ≤ H := by
    rw [← pow_mul,← Real.rpow_mul_natCast hx'.le,show δ*(↑(35*16:ℕ) : ℝ) = L by unfold δ; norm_num]
    exact ha
  have hg : Grid 0 X D (2*X) :=
    ⟨le_rfl,hx,zero_le_one.trans hl,hu,by rw [zero_add]; gcongr,by linarith⟩
  have ht := he g (one_le_pow₀ hk.one) hh hs σ
  rw [← sub_add_sub_cancel _ (diagonal F₀ 0 X D I sharp Φ) _,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact h₁.normalize hk.pos.le hx'.le (pow_pos hk.pos 35) (by positivity)
      (by rw [← pow_add]) _ _ ht
  · have hp := hg.samples (product_bv hf Φ)
    rw [diagonal_eq]
    refine (arithmetic_signal hk hg.within (zero_le_one.trans g.Pge) g.upper
      hs.within hs.sqfree ?_).trans (raw_error g hk.two hh)
    exact fun n hn => (hp.sup _ hn).trans hr

end Vaughan

end
end PrimeVariance
