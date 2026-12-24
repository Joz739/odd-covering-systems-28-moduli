import Mathlib
import Erdos7Main

open Finset
open Function
open scoped BigOperators

namespace Erdos7

set_option maxHeartbeats 0
set_option maxRecDepth 10000

/-- The four prime divisors of 1155. -/
def primes4 : Finset ℕ := {3, 5, 7, 11}

/-- The 27 divisors of 10395 which are not one of 3, 5, 7, 11 and exceed 1. -/
def avail : Finset ℕ :=
  {9, 15, 21, 27, 33, 35, 45, 55, 63, 77, 99, 105, 135, 165, 189,
    231, 297, 315, 385, 495, 693, 945, 1155, 1485, 2079, 3465, 10395}

/-- Product of the primes among 3 and 5 which do not divide `d`. -/
def refinedE (d : ℕ) : ℕ :=
  (if 3 ∣ d then 1 else 3) * (if 5 ∣ d then 1 else 5)

/-- The refined upper bound on one residue class modulo `d`. -/
def refinedCap (d : ℕ) : ℕ :=
  (10395 / (d * refinedE d)) * Nat.totient (refinedE d)

lemma avail_dvd {d : ℕ} (hd : d ∈ avail) : d ∣ 10395 := by
  have h : ∀ d ∈ avail, d ∣ 10395 := by decide +kernel
  exact h d hd

lemma avail_gt_one {d : ℕ} (hd : d ∈ avail) : 1 < d := by
  have h : ∀ d ∈ avail, 1 < d := by decide +kernel
  exact h d hd

lemma avail_not_primes4 {d : ℕ} (hd : d ∈ avail) : d ∉ primes4 := by
  have h : ∀ d ∈ avail, d ∉ primes4 := by decide +kernel
  exact h d hd

lemma avail_refined_props :
    ∀ d ∈ avail,
      d * refinedE d ∣ 10395 ∧
      Nat.Coprime d (refinedE d) ∧
      refinedE d ∣ 1155 := by
  decide +kernel

lemma coarse_sum_avail : ∑ d ∈ avail, 10395 / d = 4671 := by
  decide +kernel

lemma refined_sum_avail : ∑ d ∈ avail, refinedCap d = 3882 := by
  decide +kernel

lemma mem_avail_of_dvd {d : ℕ} (hdvd : d ∣ 10395) (hgt : 1 < d)
    (hnot : d ∉ primes4) : d ∈ avail := by
  have hne : 10395 ≠ 0 := by norm_num
  have hdmem : d ∈ Nat.divisors 10395 := Nat.mem_divisors.mpr ⟨hdvd, hne⟩
  have h : ∀ d ∈ Nat.divisors 10395, 1 < d → d ∉ primes4 → d ∈ avail := by
    decide +kernel
  exact h d hdmem hgt hnot

lemma int_dvd_sub_iff_nat_mod (n m : ℕ) (a : ℤ) (hm : 0 < m) :
    ((m : ℤ) ∣ ((n : ℤ) - a)) ↔ n % m = ((a % (m : ℤ)).toNat) := by
  have hneg : ((m : ℤ) ∣ ((n : ℤ) - a)) ↔ ((m : ℤ) ∣ (a - (n : ℤ))) := by
    constructor <;> intro h
    · have := dvd_neg.mpr h
      simpa [sub_eq_add_neg, add_comm] using this
    · have := dvd_neg.mpr h
      simpa [sub_eq_add_neg, add_comm] using this
  rw [hneg, ← Int.modEq_iff_dvd]
  have hmz : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hnonneg : 0 ≤ a % (m : ℤ) := Int.emod_nonneg _ (by omega)
  constructor
  · intro h
    have hmod : (n : ℤ) % (m : ℤ) = a % (m : ℤ) := h
    have hncast : ((n % m : ℕ) : ℤ) = a % (m : ℤ) := by
      rw [Int.natCast_mod, hmod]
    have hcast : ((n % m : ℕ) : ℤ) = ((a % (m : ℤ)).toNat : ℤ) := by
      rw [hncast, Int.toNat_of_nonneg hnonneg]
    exact_mod_cast hcast
  · intro h
    have hcast : ((n % m : ℕ) : ℤ) = ((a % (m : ℤ)).toNat : ℤ) := by exact_mod_cast h
    calc (n : ℤ) % (m : ℤ) = ((n % m : ℕ) : ℤ) := (Int.natCast_mod n m).symm
      _ = ((a % (m : ℤ)).toNat : ℤ) := hcast
      _ = a % (m : ℤ) := Int.toNat_of_nonneg hnonneg

lemma count_mul_of_periodic {p : ℕ → Prop} [DecidablePred p] {e : ℕ}
    (hp : Function.Periodic p e) (T : ℕ) :
    Nat.count p (e * T) = T * Nat.count p e := by
  induction T with
  | zero => simp
  | succ T ih =>
      have hmul : e * (T + 1) = e * T + e := by ring
      rw [hmul, Nat.count_add, ih]
      have hshift : Nat.count (fun k => p (e * T + k)) e = Nat.count p e := by
        rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
        apply congrArg Finset.card
        apply Finset.filter_congr
        intro x hx
        have hper : Function.Periodic p (e * T) := by
          have := hp.nat_mul T
          simpa [Nat.mul_comm] using this
        rw [Nat.add_comm (e * T) x, hper x]
      rw [hshift]
      ring

lemma count_coprime_ap_one (e d r : ℕ) (he : 0 < e) (hcop : Nat.Coprime d e) :
    Nat.count (fun k => Nat.Coprime (r + d * k) e) e = Nat.totient e := by
  have htot : Nat.totient e = #((Finset.range e).filter (fun x => Nat.Coprime x e)) := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    apply Finset.filter_congr
    intro x hx
    exact Nat.coprime_comm
  rw [Nat.count_eq_card_filter_range, htot]
  let f : ℕ → ℕ := fun k => (r + d * k) % e
  have hfinj : Set.InjOn f (↑(Finset.range e) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    have hmod : r + d * a ≡ r + d * b [MOD e] := hab
    have hdmod : d * a ≡ d * b [MOD e] := Nat.ModEq.add_left_cancel' r hmod
    have hcop' : Nat.gcd e d = 1 := by
      rw [Nat.gcd_comm]
      exact Nat.coprime_iff_gcd_eq_one.mp hcop
    have hkm := Nat.ModEq.cancel_left_of_coprime hcop' hdmod
    exact Nat.ModEq.eq_of_lt_of_lt hkm ha hb
  have hcardimg : (Finset.image f (Finset.range e)).card = e := by
    rw [Finset.card_image_of_injOn hfinj, Finset.card_range]
  have himg_sub : Finset.image f (Finset.range e) ⊆ Finset.range e := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    rw [Finset.mem_range] at hk ⊢
    exact Nat.mod_lt _ he
  have himg_eq : Finset.image f (Finset.range e) = Finset.range e := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [hcardimg, Finset.card_range]
  refine Finset.card_bij
    (s := (Finset.range e).filter (fun k => Nat.Coprime (r + d * k) e))
    (t := (Finset.range e).filter (fun x => Nat.Coprime x e))
    (fun k hk => f k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    obtain ⟨hklt, hkcop⟩ := hk
    refine ⟨Nat.mod_lt _ he, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one] at hkcop ⊢
    rw [(Nat.mod_modEq (r + d * k) e).gcd_eq]
    exact hkcop
  · intro a ha b hb hab
    exact hfinj (by simpa using (Finset.mem_filter.mp ha).1)
      (by simpa using (Finset.mem_filter.mp hb).1) hab
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hxlt, hxcop⟩ := hx
    have hxmem : x ∈ Finset.image f (Finset.range e) := by
      rw [himg_eq]
      exact Finset.mem_range.mpr hxlt
    rw [Finset.mem_image] at hxmem
    obtain ⟨k, hk, rfl⟩ := hxmem
    refine ⟨k, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨Finset.mem_range.mp hk, ?_⟩
    have hmod := Nat.mod_modEq (r + d * k) e
    rw [Nat.coprime_iff_gcd_eq_one] at hxcop ⊢
    rw [← hmod.gcd_eq]
    exact hxcop

lemma card_coprime_ap (e d T r : ℕ) (he : 0 < e) (hcop : Nat.Coprime d e) :
    ((Finset.range (e * T)).filter (fun k => Nat.Coprime (r + d * k) e)).card
      = T * Nat.totient e := by
  have hp : Function.Periodic (fun k => Nat.Coprime (r + d * k) e) e := by
    intro k
    dsimp only
    have harg : r + d * (k + e) = (r + d * k) + e * d := by ring
    rw [harg, Nat.coprime_add_mul_left_left]
  calc ((Finset.range (e * T)).filter (fun k => Nat.Coprime (r + d * k) e)).card
      = Nat.count (fun k => Nat.Coprime (r + d * k) e) (e * T) :=
        (Nat.count_eq_card_filter_range _ _).symm
    _ = T * Nat.count (fun k => Nat.Coprime (r + d * k) e) e :=
        count_mul_of_periodic hp T
    _ = T * Nat.totient e := by rw [count_coprime_ap_one e d r he hcop]

lemma card_class_nat (m Q : ℕ) (hm : 0 < m) (hdvd : m ∣ Q) (a : ℤ) :
    ((Finset.range Q).filter (fun n : ℕ => (m : ℤ) ∣ ((n : ℤ) - a))).card = Q / m := by
  let S : Finset ℤ :=
    (Finset.Ico (0 : ℤ) (Q : ℤ)).filter (fun x : ℤ => x ≡ a [ZMOD (m : ℤ)])
  have hS : S.card = Q / m := card_class m Q hm hdvd a
  have hcard : ((Finset.range Q).filter (fun n : ℕ => (m : ℤ) ∣ ((n : ℤ) - a))).card
      = S.card := by
    refine Finset.card_bij
      (s := (Finset.range Q).filter (fun n : ℕ => (m : ℤ) ∣ ((n : ℤ) - a)))
      (t := S) (fun n hn => (n : ℤ)) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      obtain ⟨hnlt, hdiv⟩ := hn
      simp only [S, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact_mod_cast Nat.zero_le n
      · exact_mod_cast hnlt
      · rw [Int.modEq_iff_dvd]
        have hneg : (m : ℤ) ∣ -((n : ℤ) - a) := dvd_neg.mpr hdiv
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hneg
    · intro a1 _ a2 _ h
      exact Int.ofNat.inj h
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hx
      obtain ⟨⟨hx0, hxQ⟩, hxmod⟩ := hx
      let n : ℕ := x.toNat
      have hncast : (n : ℤ) = x := Int.toNat_of_nonneg hx0
      refine ⟨n, ?_, hncast⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have : (n : ℤ) < (Q : ℤ) := by rw [hncast]; exact hxQ
        exact_mod_cast this
      · have hdiv : (m : ℤ) ∣ (x - a) := by
          have h := dvd_neg.mpr (Int.modEq_iff_dvd.mp hxmod)
          simpa [sub_eq_add_neg, add_comm] using h
        simpa [hncast] using hdiv
  rw [hcard, hS]

lemma card_class_coprime (d e Q r : ℕ) (hd : 0 < d) (he : 0 < e)
    (hcop : Nat.Coprime d e) (hde : d * e ∣ Q) (hr : r < d) :
    ((Finset.range Q).filter (fun n => n % d = r ∧ Nat.Coprime n e)).card
      = (Q / (d * e)) * Nat.totient e := by
  let T := Q / (d * e)
  have hQ : Q = d * (e * T) := by
    have h : (d * e) * T = Q := Nat.mul_div_cancel' hde
    calc Q = (d * e) * T := h.symm
      _ = d * (e * T) := by ring
  have hK : ((Finset.range (e * T)).filter (fun k => Nat.Coprime (r + d * k) e)).card
      = T * Nat.totient e := card_coprime_ap e d T r he hcop
  have hcard : ((Finset.range (e * T)).filter (fun k => Nat.Coprime (r + d * k) e)).card
      = ((Finset.range Q).filter (fun n => n % d = r ∧ Nat.Coprime n e)).card := by
    refine Finset.card_bij
      (s := (Finset.range (e * T)).filter (fun k => Nat.Coprime (r + d * k) e))
      (t := (Finset.range Q).filter (fun n => n % d = r ∧ Nat.Coprime n e))
      (fun k hk => r + d * k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hklt, hkcop⟩ := hk
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ⟨?_, hkcop⟩⟩
      · calc r + d * k < d + d * k := by omega
          _ = d * (k + 1) := by ring
          _ ≤ d * (e * T) := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hklt)
          _ = Q := hQ.symm
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · intro k1 _ k2 _ h
      have h1 : d * k1 = d * k2 := Nat.add_left_cancel h
      exact Nat.eq_of_mul_eq_mul_left hd h1
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      obtain ⟨hnlt, hnrest⟩ := hn
      obtain ⟨hnmod, hncop⟩ := hnrest
      let k := n / d
      have hndiv : n = r + d * k := by
        have h := Nat.mod_add_div n d
        rw [hnmod] at h
        exact h.symm
      refine ⟨k, ?_, hndiv.symm⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have hdk_le : d * k ≤ n := by rw [hndiv]; omega
        have hdk_lt : d * k < d * (e * T) := by
          rw [← hQ]
          omega
        exact (Nat.mul_lt_mul_left hd).mp hdk_lt
      · simpa [hndiv] using hncop
  rw [← hcard, hK]

lemma contradiction_from_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℕ) (b : ι → ℤ)
    (hinj : Function.Injective m)
    (hcov : ∀ x : ℤ, ∃ i, (m i : ℤ) ∣ (x - b i))
    (inc : Finset ℕ) (P : ℕ)
    (hinc_ps : inc ⊆ primes4) (hP_eq : P = ∏ p ∈ inc, p)
    (hPdiv : P ∣ 10395)
    (hzero : ∀ i, m i ∈ inc → (m i : ℤ) ∣ b i)
    (B : ℕ → ℕ)
    (hbound : ∀ i, m i ∉ inc →
      ((Finset.range 10395).filter
        (fun n : ℕ => ((m i : ℤ) ∣ ((n : ℤ) - b i)) ∧ Nat.Coprime n P)).card ≤ B (m i))
    (hs_filter_subset : (Finset.univ.image m).filter (fun d => d ∉ inc) ⊆ avail)
    (hBlt : ∑ d ∈ avail, B d < (10395 / P) * Nat.totient P) :
    False := by
  classical
  let WF : ι → Finset ℕ := fun i =>
    (Finset.range 10395).filter
      (fun n : ℕ => ((m i : ℤ) ∣ ((n : ℤ) - b i)) ∧ Nat.Coprime n P)
  let W : ι → ℕ := fun i => (WF i).card
  let total : ℕ := ((Finset.range 10395).filter (fun n : ℕ => Nat.Coprime n P)).card
  have htotal_le : total ≤ ∑ i, W i := by
    have hsubset : ((Finset.range 10395).filter (fun n : ℕ => Nat.Coprime n P)) ⊆
        Finset.univ.biUnion WF := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      obtain ⟨hnlt, hcop⟩ := hn
      obtain ⟨i, hi⟩ := hcov (n : ℤ)
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_univ i, ?_⟩
      simp only [WF, Finset.mem_filter, Finset.mem_range]
      exact ⟨hnlt, hi, hcop⟩
    calc total ≤ (Finset.univ.biUnion WF).card := Finset.card_le_card hsubset
      _ ≤ ∑ i, W i := Finset.card_biUnion_le
  have hPpos : 0 < P := Nat.pos_of_dvd_of_pos hPdiv (by norm_num)
  have hPQ : P * (10395 / P) = 10395 := Nat.mul_div_cancel' hPdiv
  have htotal_eq : total = (10395 / P) * Nat.totient P := by
    have hc := card_coprime_ap P 1 (10395 / P) 0 hPpos (by simp)
    simpa [total, hPQ] using hc
  have hWzero : ∀ i, m i ∈ inc → W i = 0 := by
    intro i hi
    change (WF i).card = 0
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro n hn
    simp only [WF, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnlt, hnrest⟩ := hn
    obtain ⟨hdiv, hcop⟩ := hnrest
    have hpval : m i = 3 ∨ m i = 5 ∨ m i = 7 ∨ m i = 11 := by
      simpa [primes4] using hinc_ps hi
    have hp1 : 1 < m i := by omega
    have hpnZ : (m i : ℤ) ∣ (n : ℤ) := by
      have hsum := dvd_add hdiv (hzero i hi)
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hsum
    have hpn : m i ∣ n := Int.natCast_dvd_natCast.mp hpnZ
    have hpdvdP : m i ∣ P := by
      rw [hP_eq]
      exact Finset.dvd_prod_of_mem (fun p : ℕ => p) hi
    have hgcd_dvd : m i ∣ Nat.gcd n P := Nat.dvd_gcd hpn hpdvdP
    have hgcd_pos : 0 < Nat.gcd n P :=
      Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right n P) hPpos
    have hgcd_ge : m i ≤ Nat.gcd n P := Nat.le_of_dvd hgcd_pos hgcd_dvd
    have hcopg : Nat.gcd n P = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop
    omega
  let t : Finset ι := Finset.univ.filter (fun i => m i ∉ inc)
  have hsumW : ∑ i, W i = ∑ i ∈ t, W i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hmi : m i ∈ inc
    · simp [hmi, hWzero i hmi]
    · simp [hmi]
  have hle1 : ∑ i ∈ t, W i ≤ ∑ i ∈ t, B (m i) := by
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mem_filter] at hi
    exact hbound i hi.2
  have hfilt : t.image m = (Finset.univ.image m).filter (fun d => d ∉ inc) := by
    ext d
    simp only [t, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
  have hinj_t : Set.InjOn m (↑t : Set ι) := by
    intro x _ y _ h
    exact hinj h
  have hreindex : ∑ i ∈ t, B (m i) = ∑ d ∈ (Finset.univ.image m).filter (fun d => d ∉ inc), B d := by
    rw [← hfilt]
    exact (Finset.sum_image (s := t) (f := B) (g := m) hinj_t).symm
  have hsum_le : ∑ i, W i ≤ ∑ d ∈ avail, B d := by
    calc ∑ i, W i = ∑ i ∈ t, W i := hsumW
      _ ≤ ∑ i ∈ t, B (m i) := hle1
      _ = ∑ d ∈ (Finset.univ.image m).filter (fun d => d ∉ inc), B d := hreindex
      _ ≤ ∑ d ∈ avail, B d :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_filter_subset (by intro d _ _; exact Nat.zero_le _)
  omega

lemma sum_allowed_divisors_recip_lt_one :
    (∑ d ∈ (Nat.divisors 10395).filter (fun d => 1 < d ∧ d ≠ 3),
      (1 : ℚ) / (d : ℚ)) < 1 := by
  let A := (Nat.divisors 10395).filter (fun d => 1 < d ∧ d ≠ 3)
  have hnum : ∑ d ∈ A, 10395 / d < 10395 := by
    dsimp [A]
    decide +kernel
  have hQpos : (0 : ℚ) < 10395 := by norm_num
  have hmul : (∑ d ∈ A, (1 : ℚ) / (d : ℚ)) * 10395 =
      ∑ d ∈ A, ((10395 / d : ℕ) : ℚ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    have hdvd : d ∣ 10395 := by
      have := (Finset.mem_filter.mp hd).1
      exact (Nat.mem_divisors.mp this).1
    have hdpos : (0 : ℚ) < (d : ℚ) := by
      have : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
      exact_mod_cast this
    have hmulq : (d : ℚ) * ((10395 / d : ℕ) : ℚ) = 10395 := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd : d * (10395 / d) = 10395)
    calc (1 : ℚ) / (d : ℚ) * 10395
        = (1 : ℚ) / (d : ℚ) * ((d : ℚ) * ((10395 / d : ℕ) : ℚ)) := by rw [hmulq]
      _ = ((10395 / d : ℕ) : ℚ) := by field_simp [hdpos.ne']
  have hnumq : (∑ d ∈ A, ((10395 / d : ℕ) : ℚ)) < 10395 := by
    exact_mod_cast hnum
  have hsumlt : (∑ d ∈ A, (1 : ℚ) / (d : ℚ)) * 10395 < 10395 := by
    rw [hmul]
    exact hnumq
  dsimp [A] at hsumlt ⊢
  nlinarith

theorem no_cover_10395
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) (a : ι → ℤ)
    (hm1 : ∀ i, 1 < m i) (hinj : Function.Injective m)
    (hcov : ∀ x : ℤ, ∃ i, (m i : ℤ) ∣ (x - a i))
    (hlcm : Finset.univ.lcm m = 10395)
    (hcard : Fintype.card ι = 27) : False := by
  classical
  let s : Finset ℕ := Finset.univ.image m
  have hs_card : s.card = 27 := by
    dsimp [s]
    rw [Finset.card_image_of_injective _ hinj]
    simpa using hcard
  have hs_dvd : ∀ d ∈ s, d ∣ 10395 := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨i, _, rfl⟩ := hd
    rw [← hlcm]
    exact Finset.dvd_lcm (Finset.mem_univ i)
  have hs_gt1 : ∀ d ∈ s, 1 < d := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨i, _, rfl⟩ := hd
    exact hm1 i
  have h3s : 3 ∈ s := by
    by_contra h3not
    have hge := one_le_sum_recip_of_covering m a hm1 hcov
    have hsum_img : ∑ i, (1 : ℚ) / (m i : ℚ) = ∑ d ∈ s, (1 : ℚ) / (d : ℚ) := by
      dsimp [s]
      exact (Finset.sum_image (s := Finset.univ)
        (f := fun d : ℕ => (1 : ℚ) / (d : ℚ)) (g := m)
        (by intro x _ y _ hxy; exact hinj hxy)).symm
    rw [hsum_img] at hge
    let A := (Nat.divisors 10395).filter (fun d => 1 < d ∧ d ≠ 3)
    have hsub : s ⊆ A := by
      intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨hs_dvd d hd, by norm_num⟩, hs_gt1 d hd, ?_⟩
      intro hd3
      exact h3not (by simpa [hd3] using hd)
    have hle : ∑ d ∈ s, (1 : ℚ) / (d : ℚ) ≤ ∑ d ∈ A, (1 : ℚ) / (d : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (by intro x _ _; positivity)
    have hlt : ∑ d ∈ A, (1 : ℚ) / (d : ℚ) < 1 := by
      simpa [A] using sum_allowed_divisors_recip_lt_one
    linarith

  let idx : (p : ℕ) → p ∈ s → ι := fun p hp => Classical.choose (Finset.mem_image.mp hp)
  have hidx_mem : ∀ (p : ℕ) (hp : p ∈ s), m (idx p hp) = p := by
    intro p hp
    exact (Classical.choose_spec (Finset.mem_image.mp hp)).2
  let rp : ℕ → ℕ := fun p =>
    if hp : p ∈ s then ((a (idx p hp) % (p : ℤ)).toNat) else 0
  have hpair : Set.Pairwise (primes4 : Set ℕ) (Nat.Coprime on id) := by
    intro p hp q hq hpq
    simp only [primes4, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl <;>
      first | contradiction | decide
  let cr := Nat.chineseRemainderOfFinset rp id primes4 (by decide) hpair
  let t : ℕ := cr.val
  have ht : ∀ p ∈ primes4, t ≡ rp p [MOD p] := by
    intro p hp
    exact cr.property p hp
  let b : ι → ℤ := fun i => a i - (t : ℤ)
  have hcovb : ∀ x : ℤ, ∃ i, (m i : ℤ) ∣ (x - b i) := by
    intro x
    obtain ⟨i, hi⟩ := hcov (x + (t : ℤ))
    refine ⟨i, ?_⟩
    dsimp [b]
    convert hi using 1
    ring
  have hzero_p : ∀ p ∈ primes4, p ∈ s → ∀ i, m i = p → (p : ℤ) ∣ b i := by
    intro p hp hpS i hmi
    let j : ι := idx p hpS
    have hjm : m j = p := hidx_mem p hpS
    have hcong1 : (t : ℤ) ≡ (rp p : ℤ) [ZMOD (p : ℤ)] :=
      Int.natCast_modEq_iff.mpr (ht p hp)
    have hrp : rp p = ((a j % (p : ℤ)).toNat) := by
      dsimp [rp]
      rw [dif_pos hpS]
    have hpval : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
      simpa [primes4] using hp
    have hp0n : 0 < p := by omega
    have hp_pos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp0n
    have hnonneg : 0 ≤ a j % (p : ℤ) := Int.emod_nonneg _ (by omega)
    have hcast : (rp p : ℤ) = a j % (p : ℤ) := by
      rw [hrp]
      exact Int.toNat_of_nonneg hnonneg
    have hcong2 : (rp p : ℤ) ≡ a j [ZMOD (p : ℤ)] := by
      rw [hcast]
      exact Int.mod_modEq _ _
    have hcong : (t : ℤ) ≡ a j [ZMOD (p : ℤ)] := hcong1.trans hcong2
    have hdivj : (p : ℤ) ∣ b j := by
      have := Int.modEq_iff_dvd.mp hcong
      simpa [b] using this
    have hji : j = i := hinj (hjm.trans hmi.symm)
    simpa [hji] using hdivj

  let inc : Finset ℕ := insert 3 (primes4.filter (fun p => p ∈ s))
  let P : ℕ := ∏ p ∈ inc, p
  have hinc_ps : inc ⊆ primes4 := by
    intro p hp
    simp only [inc, Finset.mem_insert, Finset.mem_filter] at hp
    rcases hp with rfl | ⟨hp4, _⟩
    · simp [primes4]
    · exact hp4
  have hP_eq : P = ∏ p ∈ inc, p := rfl
  have hzero : ∀ i, m i ∈ inc → (m i : ℤ) ∣ b i := by
    intro i hi
    exact hzero_p (m i) (hinc_ps hi)
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) i rfl
  have hs_filter_subset : (Finset.univ.image m).filter (fun d => d ∉ inc) ⊆ avail := by
    intro d hd
    rw [Finset.mem_filter] at hd
    obtain ⟨hdS, hdnot⟩ := hd
    apply mem_avail_of_dvd (hs_dvd d hdS) (hs_gt1 d hdS)
    intro hd4
    apply hdnot
    simp only [inc, Finset.mem_insert, Finset.mem_filter]
    exact Or.inr ⟨hd4, hdS⟩

  have coarse_bound : ∀ (P' : ℕ) (i : ι), m i ∉ inc →
      ((Finset.range 10395).filter (fun n : ℕ =>
        ((m i : ℤ) ∣ ((n : ℤ) - b i)) ∧ Nat.Coprime n P')).card ≤ 10395 / m i := by
    intro P' i hi
    have hmi0 : 0 < m i := by have := hm1 i; omega
    have hmidvd : m i ∣ 10395 := by
      rw [← hlcm]
      exact Finset.dvd_lcm (Finset.mem_univ i)
    have hsub : ((Finset.range 10395).filter (fun n : ℕ =>
        ((m i : ℤ) ∣ ((n : ℤ) - b i)) ∧ Nat.Coprime n P')) ⊆
        ((Finset.range 10395).filter (fun n : ℕ => (m i : ℤ) ∣ ((n : ℤ) - b i))) := by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      obtain ⟨hnlt, hrest⟩ := hn
      exact ⟨hnlt, hrest.1⟩
    calc ((Finset.range 10395).filter (fun n : ℕ =>
          ((m i : ℤ) ∣ ((n : ℤ) - b i)) ∧ Nat.Coprime n P')).card
        ≤ ((Finset.range 10395).filter (fun n : ℕ => (m i : ℤ) ∣ ((n : ℤ) - b i))).card :=
          Finset.card_le_card hsub
      _ = 10395 / m i := card_class_nat (m i) 10395 hmi0 hmidvd (b i)

  have finish_coarse : ∀ (p : ℕ), P = p → p ∣ 10395 →
      4671 < (10395 / p) * Nat.totient p → False := by
    intro p hPval hpdiv hnum
    apply contradiction_from_bound m b hinj hcovb inc P hinc_ps hP_eq
      (by rw [hPval]; exact hpdiv) hzero (fun d : ℕ => 10395 / d)
      (coarse_bound P) hs_filter_subset
    rw [hPval]
    rw [coarse_sum_avail]
    exact hnum

  have finish_refined : P = 1155 → False := by
    intro hPval
    have hPdiv : P ∣ 10395 := by rw [hPval]; norm_num
    have hbound : ∀ i, m i ∉ inc →
        ((Finset.range 10395).filter (fun n : ℕ =>
          ((m i : ℤ) ∣ ((n : ℤ) - b i)) ∧ Nat.Coprime n P)).card ≤ refinedCap (m i) := by
      intro i hi
      have hdAvail : m i ∈ avail :=
        hs_filter_subset (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hi⟩)
      have hprops := avail_refined_props (m i) hdAvail
      obtain ⟨hde, hrest⟩ := hprops
      obtain ⟨hcop, heP⟩ := hrest
      have hdpos : 0 < m i := by have := hm1 i; omega
      have hepos : 0 < refinedE (m i) := Nat.pos_of_dvd_of_pos heP (by norm_num)
      let r : ℕ := ((b i % (m i : ℤ)).toNat)
      have hnonneg : 0 ≤ b i % (m i : ℤ) :=
        Int.emod_nonneg _ (by exact_mod_cast hdpos.ne')
      have hr : r < m i := by
        have hrz : (r : ℤ) < (m i : ℤ) := by
          dsimp [r]
          rw [Int.toNat_of_nonneg hnonneg]
          exact Int.emod_lt_of_pos _ (by exact_mod_cast hdpos)
        exact_mod_cast hrz
      have hsub : ((Finset.range 10395).filter (fun n : ℕ =>
          ((m i : ℤ) ∣ ((n : ℤ) - b i)) ∧ Nat.Coprime n P)) ⊆
          ((Finset.range 10395).filter (fun n : ℕ =>
            n % (m i) = r ∧ Nat.Coprime n (refinedE (m i)))) := by
        intro n hn
        rw [Finset.mem_filter] at hn ⊢
        obtain ⟨hnlt, hrest⟩ := hn
        obtain ⟨hdiv, hcopP⟩ := hrest
        refine ⟨hnlt, ?_, ?_⟩
        · exact (int_dvd_sub_iff_nat_mod n (m i) (b i) hdpos).mp hdiv
        · have hcop1155 : Nat.Coprime n 1155 := by
            rw [hPval] at hcopP
            exact hcopP
          exact Nat.Coprime.of_dvd_right heP hcop1155
      calc ((Finset.range 10395).filter (fun n : ℕ =>
            ((m i : ℤ) ∣ ((n : ℤ) - b i)) ∧ Nat.Coprime n P)).card
          ≤ ((Finset.range 10395).filter (fun n : ℕ =>
              n % (m i) = r ∧ Nat.Coprime n (refinedE (m i)))).card :=
            Finset.card_le_card hsub
        _ = (10395 / (m i * refinedE (m i))) * Nat.totient (refinedE (m i)) :=
            card_class_coprime (m i) (refinedE (m i)) 10395 r hdpos hepos hcop hde hr
        _ = refinedCap (m i) := rfl
    apply contradiction_from_bound m b hinj hcovb inc P hinc_ps hP_eq hPdiv hzero
      refinedCap hbound hs_filter_subset
    rw [hPval]
    rw [refined_sum_avail]
    decide +kernel

  by_cases h5 : 5 ∈ s
  · by_cases h7 : 7 ∈ s
    · by_cases h11 : 11 ∈ s
      · have hPval : P = 1155 := by
          dsimp [P, inc]
          simp [primes4, h3s]
          rw [Finset.prod_filter]
          simp [h3s, h5, h7, h11]
        exact finish_refined hPval
      · have hPval : P = 105 := by
          dsimp [P, inc]
          simp [primes4, h3s]
          rw [Finset.prod_filter]
          simp [h3s, h5, h7, h11]
        exact finish_coarse 105 hPval (by norm_num) (by decide +kernel)
    · by_cases h11 : 11 ∈ s
      · have hPval : P = 165 := by
          dsimp [P, inc]
          simp [primes4, h3s]
          rw [Finset.prod_filter]
          simp [h3s, h5, h7, h11]
        exact finish_coarse 165 hPval (by norm_num) (by decide +kernel)
      · have hPval : P = 15 := by
          dsimp [P, inc]
          simp [primes4, h3s]
          rw [Finset.prod_filter]
          simp [h3s, h5, h7, h11]
        exact finish_coarse 15 hPval (by norm_num) (by decide +kernel)
  · by_cases h7 : 7 ∈ s
    · by_cases h11 : 11 ∈ s
      · have hPval : P = 231 := by
          dsimp [P, inc]
          simp [primes4, h3s]
          rw [Finset.prod_filter]
          simp [h3s, h5, h7, h11]
        exact finish_coarse 231 hPval (by norm_num) (by decide +kernel)
      · have hPval : P = 21 := by
          dsimp [P, inc]
          simp [primes4, h3s]
          rw [Finset.prod_filter]
          simp [h3s, h5, h7, h11]
        exact finish_coarse 21 hPval (by norm_num) (by decide +kernel)
    · by_cases h11 : 11 ∈ s
      · have hPval : P = 33 := by
          dsimp [P, inc]
          simp [primes4, h3s]
          rw [Finset.prod_filter]
          simp [h3s, h5, h7, h11]
        exact finish_coarse 33 hPval (by norm_num) (by decide +kernel)
      · have hPval : P = 3 := by
          dsimp [P, inc]
          simp [primes4, h3s]
          rw [Finset.prod_filter]
          simp [h3s, h5, h7, h11]
        exact finish_coarse 3 hPval (by norm_num) (by decide +kernel)

#print axioms no_cover_10395

end Erdos7
