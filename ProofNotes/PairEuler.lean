module

public import ProofNotes.PairLog
public import ProofNotes.PairFamilies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two logarithms of the pair sieve -/

open Finset Filter ArithmeticFunction
open scoped Real Classical Topology
noncomputable section
namespace PrimeVariance.Pairs
@[expose] public section

open BandOverlap

variable {s u : Finset ℕ} {n i j m p a b h q : ℕ} {C X Y Z : ℝ}

def factor (p : ℕ) := (p:ℝ) / ((p-1:ℕ):ℝ)

theorem factor_one (hp : p.Prime) : 1 ≤ factor p := by
  have hn := Nat.sub_pos_of_lt hp.one_lt
  rw [factor,one_le_div (by positivity)]
  exact_mod_cast Nat.sub_le p 1

theorem product_total (q : ℕ) [NeZero q] :
    (∏ p ∈ q.primeFactors, factor p) = total q := by
  unfold factor total
  rw [prod_div_distrib]
  have hpos : 0 < ∏ p ∈ q.primeFactors, (((p-1:ℕ):ℝ)) :=
    prod_pos fun _ hp => Nat.cast_pos.mpr (Nat.sub_pos_of_lt
      (Nat.prime_of_mem_primeFactors hp).one_lt)
  rw [div_eq_div_iff hpos.ne' (totient_pos q).ne',mul_comm _ (q.totient:ℝ)]
  simpa only [Nat.cast_mul,Nat.cast_prod] using
    congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors q)

theorem total_one (hq : 0 < q) : 1 ≤ total q := by
  unfold total
  have : NeZero q := ⟨hq.ne'⟩
  rw [one_le_div (totient_pos q)]
  exact_mod_cast Nat.totient_le q

theorem total_product (ha : 0 < a) (hb : 0 < b) : total (a*b) ≤ total a * total b := by
  have hx := Nat.totient_pos.mpr (Nat.mul_pos ha hb)
  have hy := Nat.mul_pos (Nat.totient_pos.mpr ha) (Nat.totient_pos.mpr hb)
  unfold total
  rw [div_mul_div_comm,Nat.cast_mul]
  exact div_le_div₀ (by positivity) le_rfl (by exact_mod_cast hy)
    (by exact_mod_cast Nat.totient_super_multiplicative a b)

theorem local_factor (h : ℕ) (hp : p.Prime) :
    factor p ^ 2 ≤ (1+gain h p) * (if p ∣ 2*h then factor p else 1) := by
  have he : p ∣ 2*h ↔ p = 2 ∨ p ∣ h := by
    rw [hp.dvd_mul,(Nat.prime_two.dvd_iff_eq hp.ne_one),eq_comm (a := 2)]
  have hi : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hj : 0 < (p:ℝ)-1 := sub_pos.mpr hi
  simp only [factor,Nat.cast_sub hp.one_lt.le,Nat.cast_one,gain,kappa_eq,he]
  split_ifs with hd
  · apply le_of_eq
    field_simp
    ring
  · have h₂ : (2:ℝ) < p := by
      exact_mod_cast (show 2 < p by have := hp.two_le; have hc : p ≠ 2 := fun z => hd (.inl z); omega)
    have h₃ : 0 < (p:ℝ)-2 := sub_pos.mpr h₂
    field_simp
    nlinarith

/-- Exactly one factor of (2h)/φ(2h) pays for the exceptional local factors. -/
theorem full_lower (hh : 0 < h) (hu : primeSet u) :
    total (modulus u) ^ 2 ≤ full h u * total (2*h) := by
  have : NeZero (modulus u) := ⟨(modulus_pos hu).ne'⟩
  have hh' : 0 < 2*h := by positivity
  have : NeZero (2*h) := ⟨hh'.ne'⟩
  have he : total (modulus u) = ∏ p ∈ u, factor p := by
    rw [← product_total,modulus,Nat.primeFactors_prod hu]
  have hs : {p ∈ u | p ∣ 2*h} ⊆ (2*h).primeFactors := by
    intro p hp
    obtain ⟨hl,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hu p hl,hd,hh'.ne'⟩
  rw [he,sq,← prod_mul_distrib]
  calc
    _ ≤ ∏ p ∈ u, (1+gain h p)*(if p ∣ 2*h then factor p else 1) := by
      apply prod_le_prod₀
      · exact fun _ _ => mul_self_nonneg _
      · intro p hp
        rw [← sq]
        exact local_factor h (hu p hp)
    _ ≤ _ := by
      rw [prod_mul_distrib,← full_prod,← prod_filter,← product_total]
      refine mul_le_mul_of_nonneg_left ?_ (full_pos h hu).le
      exact prod_le_prod_of_subset_of_one_le₀ hs
        (fun p hp => zero_le_one.trans (factor_one (hu p (mem_filter.mp hp).1)))
        (fun _ hp _ => factor_one (Nat.prime_of_mem_primeFactors hp))

theorem base_mass (hy : 0 ≤ Y) : bandMass (band 1 Y) ≤ total (modulus (base Y)) := by
  have hp := modulus_pos (base_prime Y)
  let : NeZero (modulus (base Y)) := ⟨hp.ne'⟩
  rw [BandOverlap.total,← local_mass]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro d hd
  obtain ⟨⟨_,hu⟩,hs⟩ := (mem_band hy d).mp hd
  have hi : d.primeFactors ⊆ base Y := by
    intro p h
    obtain ⟨hp,hd,hn⟩ := Nat.mem_primeFactors.mp h
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans
      (Nat.le_floor hu),hp⟩
  exact mem_locals.mpr ⟨(Nat.prod_primeFactors_of_squarefree hs) ▸
    prod_dvd_prod_of_subset _ _ (fun x => x) hi,hp.ne',hs⟩

/-- The factor 2 in 2h costs at most 2. -/
theorem mass_lower :
    ∀ᶠ Y : ℝ in atTop, ∀ {h : ℕ}, 0 < h →
      Real.log Y ^ 2 ≤ 16 * mass h (base Y) (Y^8) * total h := by
  obtain ⟨C,hC,hb⟩ := band_asymptotic
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 4 (2*C)))]
    with Y hy hl h hh
  obtain ⟨hl,hd⟩ := max_le_iff.mp hl
  have he := (abs_le.mp (hb le_rfl hy)).1
  rw [div_one] at he
  have hu : Real.log Y ≤ 2 * total (modulus (base Y)) := by
    linarith [base_mass (zero_le_one.trans hy)]
  have hm := half_mass h hy hl
  have ht : total (2*h) ≤ 2 * total h := by
    have hh' : total 2 = 2 := by norm_num [total,Nat.totient_prime Nat.prime_two]
    simpa only [hh'] using total_product (by decide : 0 < 2) hh
  calc
    _ ≤ (2 * total (modulus (base Y)))^2 := by gcongr
    _ = 4 * (total (modulus (base Y)))^2 := by ring
    _ ≤ 4 * (full h (base Y) * total (2*h)) :=
      mul_le_mul_of_nonneg_left (full_lower hh (base_prime Y)) (by norm_num)
    _ ≤ 4 * (2 * mass h (base Y) (Y^8) * (2 * total h)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hm ht
        (zero_le_one.trans (total_one (by positivity))) ((full_pos h (base_prime _)).le.trans hm))
        (by norm_num)
    _ = _ := by ring

/-- Only the factor h/φ(h) depends on the shift. Both primes must exceed
X^(1/64). The estimate is uniform over all strictly positive h. -/
theorem prime_pairs :
    ∀ᶠ X : ℝ in atTop, ∀ {h : ℕ}, 0 < h →
      ((twins h X (X^(1/64:ℝ))).card:ℝ) * Real.log X ^ 2 ≤ 131072 * X * total h := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/64)).eventually mass_lower]
    with X hx hm h hh
  let Y := X^(1/64:ℝ)
  have hy : 1 ≤ Y := Real.one_le_rpow hx (by norm_num)
  have hx' := zero_lt_one.trans_le hx
  have hs : (Y^8)^6 ≤ X := by
    rw [← pow_mul,show Y = X^(1/64:ℝ) from rfl,← Real.rpow_mul_natCast hx'.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num :
      (1/64:ℝ)*↑(8*6:ℕ) ≤ 1)).trans_eq (Real.rpow_one X)
  have hb := sift h (base_prime Y) (base_bound (zero_le_one.trans hy))
    (one_le_pow₀ hy) hs
  have he : Real.log X ^ 2 ≤ 65536 * mass h (base Y) (Y^8) * total h := by
    have hl := hm hh
    change Real.log Y ^ 2 ≤ _ at hl
    have hlog : Real.log Y = 1/64*Real.log X := Real.log_rpow hx' _
    rw [hlog] at hl
    change _ ≤ 16 * mass h (base Y) (Y^8) * total h at hl
    linarith
  calc
    _ ≤ ((twins h X Y).card:ℝ) * (65536 * mass h (base Y) (Y^8) * total h) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = 65536 * (((twins h X Y).card:ℝ) * mass h (base Y) (Y^8)) * total h := by ring
    _ ≤ 65536 * (2*X) * total h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num))
        (zero_le_one.trans (total_one hh))
    _ = _ := by ring

end
end PrimeVariance.Pairs
