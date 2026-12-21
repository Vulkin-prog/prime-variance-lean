module

public import PrimeVariance.BandError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The loss in the main term of §6 is confined to the edges of the band -/

open Finset Filter MeasureTheory
open scoped FourierTransform SchwartzMap ComplexConjugate Classical
noncomputable section
namespace PrimeVariance
@[expose] public section
namespace BandOverlap

variable {X Y K E D P L U J : ℝ} {a b d p q : ℕ} {σ : Sign} {s t : Finset ℕ}

def wt (a : ℕ) : ℝ := 1 / (a.totient : ℝ)
def volume (q : ℕ) (f : ℕ → ℝ) : ℝ := ∑ a ∈ locals q, wt a * f a
def total (q : ℕ) := (q : ℝ) / q.totient
def dens (q : ℕ) := (q.totient : ℝ) / q
def pairsum (q : ℕ) (f : ℕ → ℕ → ℝ) : ℝ := volume q fun a => volume q (f a)
def joints (s : Finset ℕ) (q a b : ℕ) := bandMass (slice s q a ∩ slice s q b)
def mainMass (s : Finset ℕ) (q : ℕ) := dens q * pairsum q (joints s q)

theorem wt_nonneg (a : ℕ) : 0 ≤ wt a := by unfold wt; positivity
theorem pos (ha : a ∈ locals q) : 0 < a :=
  Nat.pos_of_ne_zero (mem_locals.mp ha).2.2.ne_zero

theorem dens_nonneg (q : ℕ) : 0 ≤ dens q := by unfold dens; positivity

theorem cancel (q : ℕ) [NeZero q] : dens q * total q = 1 := by
  have h := NeZero.pos q
  have ht := Nat.totient_pos.mpr h
  unfold dens total
  field_simp

theorem volume_const (q : ℕ) [NeZero q] (c : ℝ) : volume q (fun _ => c) = total q * c := by
  simpa only [volume,wt,total,← sum_mul,bandMass] using
    congrArg (· * c) (local_mass q)

theorem volume_mono {f g : ℕ → ℝ} (h : ∀ a ∈ locals q, f a ≤ g a) :
    volume q f ≤ volume q g :=
  sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (wt_nonneg a)

theorem volume_add (q : ℕ) (f g : ℕ → ℝ) :
    volume q (fun a => f a + g a) = volume q f + volume q g := by
  simp only [volume, mul_add, sum_add_distrib]

theorem volume_mul (q : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    volume q (fun a => c * f a) = c * volume q f := by
  simp only [volume, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem volume_slices (hs : ∀ d ∈ s, Squarefree d) (q : ℕ) [NeZero q] :
    volume q (fun a => bandMass (slice s q a)) = bandMass s :=
  (bandMass_slices hs q).symm

theorem pairsum_mono {f g : ℕ → ℕ → ℝ}
    (h : ∀ a ∈ locals q, ∀ b ∈ locals q, f a b ≤ g a b) :
    pairsum q f ≤ pairsum q g :=
  volume_mono fun a ha => volume_mono (h a ha)

theorem pairsum_add (q : ℕ) (f g : ℕ → ℕ → ℝ) :
    pairsum q (fun a b => f a b + g a b) = pairsum q f + pairsum q g := by
  simp only [pairsum,volume_add]

theorem pairsum_mul (q : ℕ) (c : ℝ) (f : ℕ → ℕ → ℝ) :
    pairsum q (fun a b => c * f a b) = c * pairsum q f := by
  simp only [pairsum,volume_mul]

theorem pairsum_swap (q : ℕ) (f : ℕ → ℕ → ℝ) :
    pairsum q f = pairsum q (fun a b => f b a) := by
  simp only [pairsum,volume,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem pairsum_left (q : ℕ) [NeZero q] (f : ℕ → ℝ) :
    pairsum q (fun a _ => f a) = total q * volume q f := by
  simp only [pairsum,volume_const,volume_mul]

theorem mass_mono (h : s ⊆ t) : bandMass s ≤ bandMass t :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

theorem mass_union (s t : Finset ℕ) : bandMass (s ∪ t) ≤ bandMass s + bandMass t :=
  (le_add_of_nonneg_right (bandMass_nonneg (s ∩ t))).trans_eq
    (sum_union_inter (f := fun d : ℕ => 1 / (d.totient : ℝ)))

theorem mainMass_le (hs : ∀ d ∈ s, Squarefree d) (q : ℕ) [NeZero q] :
    mainMass s q ≤ bandMass s := by
  have hi : pairsum q (joints s q) ≤ pairsum q (fun a _ => bandMass (slice s q a)) :=
    pairsum_mono fun _ _ _ _ => mass_mono inter_subset_left
  apply (mul_le_mul_of_nonneg_left hi (dens_nonneg q)).trans_eq
  rw [pairsum_left,volume_slices hs,← mul_assoc,cancel,one_mul]

/-- A factor at most a can cross only an interval of multiplicative width a.
The lower endpoint may be below one. -/
theorem edge_mass {C : ℝ} (h : ∀ {V W : ℝ}, 1 ≤ V → V ≤ W →
    |bandMass (band V W) - Real.log (W/V)| ≤ C)
    (hP : 1 ≤ P) (ha : 0 < a) :
    bandMass (band (P/a) P) ≤ C + Real.log a := by
  have hp := zero_lt_one.trans_le hP
  have hm := div_le_self hp.le (by exact_mod_cast ha : (1:ℝ) ≤ a)
  have he : band (P/a) P ⊆ band (max 1 (P/a)) P := by
    intro l hl
    obtain ⟨⟨hl,hu⟩,hc⟩ := (mem_band hp.le l).mp hl
    exact (mem_band hp.le l).mpr ⟨⟨max_le
      (by exact_mod_cast Nat.pos_of_ne_zero hc.ne_zero) hl,hu⟩,hc⟩
  apply (mass_mono he).trans
  apply (sub_le_iff_le_add.mp (le_of_abs_le (h (le_max_left _ _) (max_le hP hm)))).trans
  apply add_le_add_right
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ (by positivity : 0 < (a:ℝ))).mp (le_max_right _ _)

/-- The upper edge is charged to ad in the band, the lower one to bd
below it. This asymmetry lets us sum over the *other* divisor. -/
theorem crossing (hL : 1 ≤ L) (hP : L ≤ P) (ha : a ∈ locals q) (hb : b ∈ locals q) :
    slice (band L P) q a ⊆
      (slice (band L P) q a ∩ slice (band L P) q b) ∪
        slice (band (P/b) P) q a ∪ slice (band (L/a) L) q b := by
  intro d hd
  have hl := zero_lt_one.trans_le hL
  have hp := hl.trans_le hP
  have ha' := pos ha
  have hb' := pos hb
  obtain ⟨hc,had⟩ := (mem_slice ha').mp hd
  obtain ⟨⟨hlo,hhi⟩,hs⟩ := (mem_band hp.le _).mp had
  have hf := Nat.squarefree_mul_iff.mpr ⟨hc.symm.coprime_dvd_left (mem_locals.mp hb).1,
    (mem_locals.mp hb).2.2,(Nat.squarefree_mul_iff.mp hs).2.2⟩
  have hy : (d:ℝ) ≤ ↑(a*d) := by exact_mod_cast Nat.le_mul_of_pos_left d ha'
  have hz : (d:ℝ) ≤ ↑(b*d) := by exact_mod_cast Nat.le_mul_of_pos_left d hb'
  rcases le_total L (↑(b*d) : ℝ) with h₁ | h₁
  · apply mem_union_left
    rcases le_total (↑(b*d) : ℝ) P with h₂ | h₂
    · exact mem_union_left _ (mem_inter.mpr ⟨hd,(mem_slice hb').mpr
        ⟨hc,(mem_band hp.le _).mpr ⟨⟨h₁,h₂⟩,hf⟩⟩⟩)
    · apply mem_union_right
      refine (mem_slice ha').mpr ⟨hc,(mem_band hp.le _).mpr ⟨⟨?_,hhi⟩,hs⟩⟩
      apply le_trans _ hy
      rw [div_le_iff₀ (by positivity),mul_comm,← Nat.cast_mul]
      exact h₂
  · apply mem_union_right
    refine (mem_slice hb').mpr ⟨hc,(mem_band hl.le _).mpr ⟨⟨?_,h₁⟩,hf⟩⟩
    apply le_trans _ hz
    rw [div_le_iff₀ (by positivity),mul_comm,← Nat.cast_mul]
    exact hlo

theorem crossing_mass (hL : 1 ≤ L) (hP : L ≤ P) (ha : a ∈ locals q) (hb : b ∈ locals q) :
    bandMass (slice (band L P) q a) ≤ joints (band L P) q a b +
      bandMass (slice (band (P/b) P) q a) + bandMass (slice (band (L/a) L) q b) :=
  ((mass_mono (crossing hL hP ha hb)).trans (mass_union _ _)).trans
    (add_le_add_left (mass_union _ _) _)

theorem spread_cost [NeZero q] {C : ℝ} (h : ∀ {V W : ℝ}, 1 ≤ V → V ≤ W →
    |bandMass (band V W) - Real.log (W/V)| ≤ C)
    (hP : 1 ≤ P) :
    pairsum q (fun a b => bandMass (slice (band (P/a) P) q b)) ≤
      total q * C + volume q (fun a => Real.log a) := by
  have aux (a : ℕ) (ha : a ∈ locals q) :
      volume q (fun b => bandMass (slice (band (P/a) P) q b)) ≤ C + Real.log a := by
    rw [volume_slices (fun _ h => band_sqfree h)]
    exact edge_mass h hP (pos ha)
  exact (volume_mono aux).trans_eq (by rw [volume_add,volume_const])

/-- No factor q/φ(q) is lost in estimating the edge error. -/
theorem mainMass_lower [NeZero q] {C : ℝ} (h : ∀ {V W : ℝ}, 1 ≤ V → V ≤ W →
    |bandMass (band V W) - Real.log (W/V)| ≤ C)
    (hL : 1 ≤ L) (hP : L ≤ P) :
    bandMass (band L P) ≤ mainMass (band L P) q +
      2 * (C + dens q * volume q (fun a => Real.log a)) := by
  have h₀ := pairsum_mono (q := q) (fun _ ha _ hb => crossing_mass hL hP ha hb)
  rw [pairsum_left,volume_slices (fun _ h => band_sqfree h),pairsum_add,pairsum_add,
    pairsum_swap q (fun a b => bandMass (slice (band (P/b) P) q a))] at h₀
  have h₁ := h₀.trans (add_le_add (add_le_add_right
    (spread_cost (q := q) h (hL.trans hP)) _) (spread_cost h hL))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (dens_nonneg q)
  rw [← mul_assoc,cancel,one_mul] at h₂
  refine h₂.trans_eq ?_
  unfold mainMass
  simp only [mul_add,← mul_assoc,cancel,one_mul]
  ring

end BandOverlap

end
end PrimeVariance
