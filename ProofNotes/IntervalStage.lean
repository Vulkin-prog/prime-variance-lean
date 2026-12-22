module

public import ProofNotes.IntervalTotal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A mixed estimate with explicit finite conditions -/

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
open Smooth Exc Translate
variable {χ : DC q} {t₁ o N₀ s₀ l₀ v₀ p₀ : ℕ} {k₀ : ℤ} {φ ψ : ℝ → ℂ}
variable {η ξ ρ α β γ : ℝ}
open MeasureTheory

variable (h : StripStage X A K φ Φ)
include h
theorem setting (g : Gap q X Z H P₀ P) (hr : 1 ≤ R) (hu : R^3 ≤ H)
    (hp : Room X Z q R P)
    (hi : Support I b P₀ P K) (hd : r ∈ q.divisors) :
    WideStrip X Z q (Z/q) K R P₀ P A (↑(q/r)) r I b (sample φ X Z) Φ := by
  have hq := g.qpos
  have hz : 1 ≤ Z := (show (1:ℝ) ≤ q by exact_mod_cast g.pos).trans g.below
  have hy := g.Yge
  have hr' := Nat.pos_of_mem_divisors hd
  have hre := Nat.le_of_dvd g.pos (Nat.dvd_of_mem_divisors hd)
  have he : Z/r = Z/q * (↑(q/r):ℝ) := by
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity)]
    field_simp
  have hP := zero_le_one.trans g.Pge
  exact ⟨h.control,h.allowance,h.parts,h.height,hz,g.height,hr,hy,
    (mul_le_mul_of_nonneg_left hu (zero_le_one.trans hy)).trans g.low,hP,
    g.upper,hp,div_mul_cancel₀ _ hq.ne',hi,by exact_mod_cast Nat.div_pos hre hr',
    he,hr',(Nat.cast_le.mpr hre).trans g.below,fun _ => (weight_le_size _ _ _ _).trans h.size,
    h.cutoff,h.variation,h.samples hz g.height,h.mass hz g.height⟩

theorem finite (g : Gap q X Z H P₀ P) (hr : 1 ≤ R)
    (hu : R^3 ≤ H) (hp : Room X Z q R P)
    (hi : Support I b P₀ P K) (σ : Sign) :
    ‖discrepancy q σ (interval X Z) (sample φ X Z) (translate Φ X Z) I b‖ ≤
      q * K^2 * (P*K^8*(6*(Z/q)) + 72*K^193*Z/R) + 2*(2*X)*K^6 := by
  have hx := g.Xpos
  have hz : 1 ≤ Z := (show (1:ℝ) ≤ q by exact_mod_cast g.pos).trans g.below
  have hk := h.control.pos
  have hy := g.Yge
  have hg := short_grid hz g.height
  have : NeZero q := ⟨g.pos.ne'⟩
  let U := fun (c : Sign) (r : ℕ) => stripSet c X Z r
  have ha (n : ℕ) (hn : n ∈ interval X Z) : ‖mangoldtWeight (sample φ X Z) n‖ ≤ Λ n*K := by
    rw [mangoldt_norm]
    exact mul_le_mul_of_nonneg_left ((h.samples hz g.height).sup _ hn) vonMangoldt_nonneg
  apply reduction σ h.control (g.below.trans (by linarith [g.height])) hi (zero_le_one.trans g.Pge)
    g.upper (by simpa only [one_mul] using hg.within) ha (fun _ => (weight_le_size _ _ _ _).trans h.size)
    (hg.finite h.cutoff) (fun n _ => hg.negative h.cutoff n) U
    (fun c r hr' => ((setting h g hr hu hp hi hr').range c).nz)
    (fun c n hn r hr' => strip_covers hz g.height (Nat.pos_of_mem_divisors hr') h.cutoff hn)
    (by positivity) (by positivity) ?_ ?_
  · intro c r hd
    exact ((setting h g hr hu hp hi hd).card c).trans_eq (by ring)
  · intro c r hd e he
    have hq := (Nat.dvd_of_mem_divisors he).trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    have heX := (Nat.cast_le.mpr (Nat.le_of_dvd g.pos hq)).trans g.below
    have hd' := Nat.pos_of_mem_divisors he
    have hde := Nat.div_pos (Nat.le_of_dvd g.pos (Nat.dvd_of_mem_divisors hd))
      (Nat.pos_of_mem_divisors hd)
    exact (setting h g hr hu hp hi hd).expansion hd' (heX.trans (by linarith [g.height]))
      (Nat.cast_le.mpr (Nat.le_of_dvd hde (Nat.dvd_of_mem_divisors he))) c

end
end PrimeVariance.IntervalPair
