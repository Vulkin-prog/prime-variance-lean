module

public import PrimeVariance.Test
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Divisor pairs, flags and Ramanujan factors -/

open Finset Filter ArithmeticFunction
open scoped ComplexConjugate Classical Moebius
noncomputable section
namespace PrimeVariance
@[expose] public section

variable {R : Type*} [AddCommMonoid R] {a b d n : ℕ}

theorem sum_coprime_divisors (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : a.Coprime b) (f : ℕ → R) :
    ∑ c ∈ (a*b).divisors, f c = ∑ s ∈ a.divisors, ∑ t ∈ b.divisors, f (s*t) := by
  rw [← sum_product' _ _ (fun s t => f (s*t))]
  symm
  have hd (x : ℕ × ℕ) (hx : x ∈ a.divisors ×ˢ b.divisors) :
      x.1 ∣ a ∧ x.2 ∣ b :=
    ⟨Nat.dvd_of_mem_divisors (mem_product.mp hx).1, Nat.dvd_of_mem_divisors (mem_product.mp hx).2⟩
  have h₁ (x : ℕ × ℕ) (hx : x ∈ a.divisors ×ˢ b.divisors) :
      (x.1 * x.2).gcd a = x.1 := by
    rw [mul_comm]
    exact Nat.gcd_mul_of_coprime_of_dvd (hc.symm.coprime_dvd_left (hd x hx).2) (hd x hx).1
  have h₂ (x : ℕ × ℕ) (hx : x ∈ a.divisors ×ˢ b.divisors) :
      (x.1 * x.2).gcd b = x.2 :=
    Nat.gcd_mul_of_coprime_of_dvd (hc.coprime_dvd_left (hd x hx).1) (hd x hx).2
  refine sum_bij (fun x _ => x.1 * x.2) (fun x hx =>
    Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (hd x hx).1 (hd x hx).2,mul_ne_zero ha hb⟩)
    ?_ ?_ (fun _ _ => rfl)
  · intro x hx y hy he
    exact Prod.ext (by rw [← h₁ x hx, ← h₁ y hy, he]) (by rw [← h₂ x hx, ← h₂ y hy, he])
  · intro c hc'
    exact ⟨(c.gcd a,c.gcd b),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,ha⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hb⟩⟩,
      (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr (Nat.dvd_of_mem_divisors hc')⟩

theorem sum_divisor_chain (n : ℕ) (f : ℕ → ℕ → R) :
    ∑ b ∈ n.divisors, ∑ s ∈ b.divisors, f b s =
      ∑ s ∈ n.divisors, ∑ t ∈ (n / s).divisors, f (s*t) s := by
  have he (b : ℕ) (hb : b ∈ n.divisors) :
      b.divisors = n.divisors.filter (fun s => s ∣ b) := by
    obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hb
    ext s
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.1.trans hd, hn⟩, h.1⟩,fun h => ⟨h.2,(Nat.pos_of_mem_divisors hb).ne'⟩⟩
  calc
    _ = ∑ b ∈ n.divisors, ∑ s ∈ n.divisors, if s ∣ b then f b s else 0 := by
      exact sum_congr rfl fun b hb => by rw [he b hb, sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun s hs => ?_
      rw [← sum_filter]
      have hd := Nat.dvd_of_mem_divisors hs
      have hs₀ := Nat.pos_of_mem_divisors hs
      have hn := (Nat.mem_divisors.mp hs).2
      have hn' : n / s ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hs₀.ne',Nat.le_of_dvd (by omega) hd⟩
      symm
      refine sum_bij (fun t _ => s*t) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd).mp
          (Nat.dvd_of_mem_divisors ht),hn⟩,dvd_mul_right _ _⟩
      · intro i _ j _ he
        exact Nat.eq_of_mul_eq_mul_left hs₀ he
      · intro b hb
        obtain ⟨hb,⟨t,rfl⟩⟩ := mem_filter.mp hb
        exact ⟨t,Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd).mpr
          (Nat.dvd_of_mem_divisors hb),hn'⟩,rfl⟩


theorem ramanujan_mul (ha : a ≠ 0) (hb : b ≠ 0) (hc : a.Coprime b) (w : ℤ) :
    ramanujan (a*b) w = ramanujan a w * ramanujan b w := by
  simp only [ramanujan, sum_filter]
  rw [sum_coprime_divisors ha hb hc, sum_mul]
  refine sum_congr rfl fun s hs => ?_
  rw [mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have hsa := Nat.dvd_of_mem_divisors hs
  have htb := Nat.dvd_of_mem_divisors ht
  have hst := (hc.coprime_dvd_left hsa).coprime_dvd_right htb
  have hst' := (hc.coprime_dvd_left (Nat.div_dvd_of_dvd hsa)).coprime_dvd_right
    (Nat.div_dvd_of_dvd htb)
  have he : s*t ∣ w.natAbs ↔ s ∣ w.natAbs ∧ t ∣ w.natAbs :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
      fun h => hst.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp only [he, ← Nat.div_mul_div_comm hsa htb, isMultiplicative_moebius.map_mul_of_coprime hst',
    Int.cast_mul, Nat.cast_mul]
  by_cases hs' : s ∣ w.natAbs <;> by_cases ht' : t ∣ w.natAbs <;> simp [hs',ht']; ring

theorem ramanujan_of_dvd {w : ℤ} (h : a ∣ w.natAbs) :
    ramanujan a w = (a.totient : ℂ) := by
  have he := DFunLike.congr_fun (coe_id_mul_coe_moebius ℂ) a
  rw [ArithmeticFunction.mul_apply] at he
  simp only [intCoe_apply, natCoe_apply, id_apply, totient_apply] at he
  rw [Nat.sum_divisorsAntidiagonal (fun d k => (d : ℂ) * (moebius k : ℂ))] at he
  rw [ramanujan, filter_true_of_mem (fun d hd => (Nat.dvd_of_mem_divisors hd).trans h)]
  exact he

theorem ramanujan_gcd_eq (ha : Squarefree a) (w : ℤ) :
    ramanujan a w = (moebius (a / a.gcd w.natAbs) : ℂ) * (a.gcd w.natAbs).totient := by
  let g := a.gcd w.natAbs
  have hg := Nat.gcd_dvd_left a w.natAbs
  have hg' := Nat.gcd_dvd_right a w.natAbs
  have hc : (a / g).Coprime w.natAbs := Nat.coprime_div_gcd_of_squarefree ha
  have h₀ : a / g * g = a := Nat.div_mul_cancel hg
  obtain ⟨hx,hy,hz⟩ := Nat.squarefree_mul_iff.mp (h₀.symm ▸ ha : Squarefree (a / g * g))
  exact (congrArg (fun l => ramanujan l w) h₀.symm).trans
    ((ramanujan_split hy.ne_zero hz.ne_zero hx hc).trans
      (by rw [ramanujan_of_dvd hg']))

theorem ramanujan_norm_gcd (ha : Squarefree a) (w : ℤ) :
    ‖ramanujan a w‖ ≤ (a.gcd w.natAbs : ℝ) := by
  rw [ramanujan_gcd_eq ha, norm_mul, Complex.norm_natCast]
  exact (mul_le_of_le_one_left (by positivity) (norm_moebius_le _)).trans
    (Nat.cast_le.mpr (Nat.totient_le _))

theorem ramanujan_conj (a : ℕ) (w : ℤ) : conj (ramanujan a w) = ramanujan a w := by
  simp [ramanujan]

theorem moebius_totient_inv (hn : Squarefree n) :
    ∑ d ∈ n.divisors, (moebius (n/d) : ℂ) * (d / (d.totient : ℂ)) =
      1 / (n.totient : ℂ) := by
  rw [← Nat.sum_divisorsAntidiagonal' (fun s t => (moebius s : ℂ) * (t / (t.totient : ℂ)))]
  apply (sum_eq_iff_sum_mul_moebius_eq_on
    (f := fun m => 1 / (m.totient : ℂ)) (g := fun m => m / (m.totient : ℂ))
    {m : ℕ | Squarefree m} (fun _ _ h hu => Squarefree.squarefree_of_dvd h hu)).mp _
    n (Nat.pos_of_ne_zero hn.ne_zero) hn
  intro m hm hs
  have : NeZero m := ⟨hm.ne'⟩
  have he : locals m = m.divisors := by
    exact filter_true_of_mem fun d hd => Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd) hs
  have hc := congrArg Complex.ofReal (local_mass m)
  simpa only [bandMass, he, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast] using hc

/-- Average of the shifted Ramanujan factor over the units. -/
theorem moebius_ramanujan (hn : Squarefree n) (w : ℤ) :
    ∑ t ∈ n.divisors with t.Coprime w.natAbs,
        (moebius (n/t) : ℂ) * (t / (t.totient : ℂ)) =
      moebius n * ramanujan n w / n.totient := by
  let g := n.gcd w.natAbs
  let v := n / g
  have hgn : g ∣ n := Nat.gcd_dvd_left _ _
  have hgw : g ∣ w.natAbs := Nat.gcd_dvd_right _ _
  have hv : v.Coprime w.natAbs := Nat.coprime_div_gcd_of_squarefree hn
  have hgv : g*v = n := Nat.mul_div_cancel' hgn
  have hsf : Squarefree (g*v) := hgv.symm ▸ hn
  obtain ⟨hc,hg,hv'⟩ := Nat.squarefree_mul_iff.mp hsf
  have hx : n.divisors.filter (fun t => t.Coprime w.natAbs) = v.divisors := by
    ext t
    rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨fun h => ⟨(h.2.coprime_dvd_right hgw).dvd_of_dvd_mul_left ?_,hv'.ne_zero⟩,
      fun h => ⟨⟨?_,hn.ne_zero⟩,hv.coprime_dvd_left h.1⟩⟩
    · rw [hgv]; exact h.1.1
    · exact h.1.trans (Nat.div_dvd_of_dvd hgn)
  have he (t : ℕ) (ht : t ∈ v.divisors) :
      (moebius (n/t) : ℂ) * (t / (t.totient : ℂ)) =
        moebius g * ((moebius (v/t) : ℂ) * (t / (t.totient : ℂ))) := by
    have hd := Nat.dvd_of_mem_divisors ht
    have hnt : n/t = g*(v/t) := by rw [← Nat.mul_div_assoc g hd, hgv]
    rw [hnt, isMultiplicative_moebius.map_mul_of_coprime
      (hc.coprime_dvd_right (Nat.div_dvd_of_dvd hd)), Int.cast_mul, mul_assoc]
  rw [hx, sum_congr rfl he, ← mul_sum, moebius_totient_inv hv', ramanujan_gcd_eq hn]
  have hmu : (moebius n : ℂ) = (moebius g : ℂ) * moebius v := by
    rw [← Int.cast_mul, ← isMultiplicative_moebius.map_mul_of_coprime hc, hgv]
  have hφ : (n.totient : ℂ) = (g.totient : ℂ) * v.totient := by
    rw [← Nat.cast_mul, ← Nat.totient_mul hc, hgv]
  have hsq : (moebius v : ℂ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hv'
  have hg₀ := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hg.ne_zero)
  have hv₀ := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hv'.ne_zero)
  change _ = (moebius n : ℂ) * (moebius v * (g.totient : ℂ)) / n.totient
  rw [hmu,hφ]
  field_simp
  ring_nf
  rw [hsq]

end
end PrimeVariance
