import Erdos7SimpsonGen
import Erdos7BFConditional

open Finset

namespace Erdos7

set_option maxHeartbeats 0

/-! ### Base-`p` digits and modular decomposition -/

lemma mod_pow_succ_digits (p : ℕ) (hp : p.Prime) (e n : ℕ) :
    n % p ^ (e + 1) = n % p ^ e + (n / p ^ e % p) * p ^ e := by
  let q := n / p ^ e
  let r := n % p ^ e
  have hn : p ^ e * q + r = n := by
    simpa [q, r, mul_comm] using Nat.div_add_mod n (p ^ e)
  have hq : q = q % p + p * (q / p) := by
    simpa [mul_comm] using (Nat.mod_add_div q p).symm
  have hdecomp : p ^ e * q + r = (p ^ e * (q % p) + r) + (p ^ e * p) * (q / p) := by
    calc
      p ^ e * q + r = p ^ e * (q % p + p * (q / p)) + r :=
        congrArg (fun x => p ^ e * x + r) hq
      _ = (p ^ e * (q % p) + r) + (p ^ e * p) * (q / p) := by ring
  have hmain : (p ^ e * q + r) % (p ^ e * p) = p ^ e * (q % p) + r := by
    rw [hdecomp, Nat.add_mul_mod_self_left]
    have hqmod : q % p < p := Nat.mod_lt _ hp.pos
    have hr : r < p ^ e := Nat.mod_lt _ (pow_pos hp.pos e)
    have hlt : p ^ e * (q % p) + r < p ^ e * p := by
      have h1 : p ^ e * (q % p) + r < p ^ e * (q % p) + p ^ e := by omega
      have h2 : p ^ e * (q % p) + p ^ e = p ^ e * (q % p + 1) := by ring
      have h3 : q % p + 1 ≤ p := Nat.succ_le_of_lt hqmod
      have h4 : p ^ e * (q % p + 1) ≤ p ^ e * p := Nat.mul_le_mul_left _ h3
      omega
    rw [Nat.mod_eq_of_lt hlt]
  calc
    n % p ^ (e + 1) = (p ^ e * q + r) % (p ^ e * p) := by
      conv_lhs => rw [← hn, Nat.pow_succ]
    _ = p ^ e * (q % p) + r := hmain
    _ = n % p ^ e + (n / p ^ e % p) * p ^ e := by
      simp only [q, r]
      ring

lemma mod_pow_eq_sum_digits (p : ℕ) (hp : p.Prime) :
    ∀ (e n : ℕ), n % p ^ e = ∑ j ∈ Finset.range e, (n / p ^ j % p) * p ^ j := by
  intro e
  induction e with
  | zero =>
      intro n
      simp [Nat.mod_one]
  | succ e ih =>
      intro n
      rw [mod_pow_succ_digits p hp e n, ih n, Finset.sum_range_succ]

lemma div_pow_mod_eq (p : ℕ) (hp : p.Prime) (j n : ℕ) :
    n / p ^ j % p = n % p ^ (j + 1) / p ^ j := by
  rw [mod_pow_succ_digits p hp j n]
  have hpos : 0 < p ^ j := pow_pos hp.pos j
  have hr : n % p ^ j < p ^ j := Nat.mod_lt _ hpos
  rw [Nat.add_mul_div_right _ _ hpos]
  rw [Nat.div_eq_of_lt hr]
  omega

lemma digits_eq_iff_mod_eq (p : ℕ) (hp : p.Prime) (e n m : ℕ) :
    (∀ j < e, n / p ^ j % p = m / p ^ j % p) ↔ n % p ^ e = m % p ^ e := by
  constructor
  · intro h
    rw [mod_pow_eq_sum_digits p hp e n, mod_pow_eq_sum_digits p hp e m]
    apply Finset.sum_congr rfl
    intro j hj
    rw [h j (Finset.mem_range.mp hj)]
  · intro h j hj
    rw [div_pow_mod_eq p hp j n, div_pow_mod_eq p hp j m]
    have hdvd : p ^ (j + 1) ∣ p ^ e := Nat.pow_dvd_pow p (Nat.succ_le_of_lt hj)
    have hm : n % p ^ (j + 1) = m % p ^ (j + 1) := by
      calc
        n % p ^ (j + 1) = (n % p ^ e) % p ^ (j + 1) := (Nat.mod_mod_of_dvd n hdvd).symm
        _ = (m % p ^ e) % p ^ (j + 1) := by rw [h]
        _ = m % p ^ (j + 1) := Nat.mod_mod_of_dvd m hdvd
    rw [hm]

lemma eq_of_digits_eq_of_lt (p : ℕ) (hp : p.Prime) (e n m : ℕ)
    (hn : n < p ^ e) (hm : m < p ^ e)
    (h : ∀ j < e, n / p ^ j % p = m / p ^ j % p) : n = m := by
  have hmod : n % p ^ e = m % p ^ e := (digits_eq_iff_mod_eq p hp e n m).mp h
  rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hm] at hmod

lemma digits_eq_zero_of_dvd (p : ℕ) (hp : p.Prime) {e n : ℕ} (hdvd : p ^ e ∣ n) :
    ∀ j < e, n / p ^ j % p = 0 := by
  have hmod : n % p ^ e = 0 := Nat.mod_eq_zero_of_dvd hdvd
  intro j hj
  have h := (digits_eq_iff_mod_eq p hp e n 0).mpr (by simpa using hmod)
  simpa using h j hj

lemma sum_fin_digits_lt_pow (p e : ℕ) (_hp : 0 < p) (d : Fin e → Fin p) :
    (∑ i : Fin e, (d i).val * p ^ i.val) < p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one]
      let S : ℕ := ∑ i : Fin e, (d i.succ).val * p ^ i.val
      have htail : (∑ i : Fin e, (d i.succ).val * p ^ i.succ.val) = p * S := by
        dsimp [S]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      rw [htail]
      have hSlt : S < p ^ e := ih (fun i => d i.succ)
      have hd0 : (d 0).val < p := (d 0).isLt
      have hSle : S + 1 ≤ p ^ e := Nat.succ_le_of_lt hSlt
      have hmul : p * S + p ≤ p * p ^ e := by
        calc
          p * S + p = p * (S + 1) := by ring
          _ ≤ p * p ^ e := Nat.mul_le_mul_left p hSle
      rw [pow_succ']
      omega

lemma sum_fin_digits_digit (p : ℕ) (hp : 0 < p) :
    ∀ (e : ℕ) (d : Fin e → Fin p) (j : Fin e),
      (∑ i : Fin e, (d i).val * p ^ i.val) / p ^ j.val % p = (d j).val := by
  intro e
  induction e with
  | zero =>
      intro d j
      exact Fin.elim0 j
  | succ e ih =>
      intro d j
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one]
      let S : ℕ := ∑ i : Fin e, (d i.succ).val * p ^ i.val
      have htail : (∑ i : Fin e, (d i.succ).val * p ^ i.succ.val) = p * S := by
        dsimp [S]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ]
        ring
      rw [htail]
      have hd0 : (d 0).val < p := (d 0).isLt
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
      · intro j'
        have hdiv : ((d 0).val + p * S) / p = S := by
          rw [mul_comm p S, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hd0]
          simp
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
        rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
        simpa [S] using ih (fun i => d i.succ) j'

/-! ### The coordinate space and digit map -/

abbrev BFCoord (Q : ℕ) :=
  Σ p : {p : ℕ // p ∈ Q.primeFactors}, Fin (Q.factorization p.1)

abbrev BFS (Q : ℕ) (c : BFCoord Q) : Type := Fin c.1.1

def BFDigit (p : ℕ) (hp : p.Prime) (j n : ℕ) : Fin p :=
  ⟨n / p ^ j % p, Nat.mod_lt _ hp.pos⟩

def BFPhi (Q n : ℕ) : (c : BFCoord Q) → BFS Q c :=
  fun c => BFDigit c.1.1 (Nat.prime_of_mem_primeFactors c.1.2) c.2.1 n

lemma modEq_prod_of_coprime {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ}
    {a b : ℕ} (hco : (s : Set ι).Pairwise (Function.onFun Nat.Coprime f))
    (h : ∀ i ∈ s, a ≡ b [MOD f i]) : a ≡ b [MOD ∏ i ∈ s, f i] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [Nat.modEq_one]
  | insert x t hx ih =>
      rw [Finset.prod_insert hx]
      have hco' : (t : Set ι).Pairwise (Function.onFun Nat.Coprime f) := by
        intro i hi j hj hij
        exact hco (by simp [hi]) (by simp [hj]) hij
      have hxt : Nat.Coprime (f x) (∏ i ∈ t, f i) := by
        rw [Nat.coprime_prod_right_iff]
        intro i hi
        have hix : i ≠ x := fun h => hx (h ▸ hi)
        exact hco (by simp) (by simp [hi]) (Ne.symm hix)
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hxt]
      exact ⟨h x (Finset.mem_insert_self x t),
        ih hco' (fun i hi => h i (Finset.mem_insert_of_mem hi))⟩

lemma prime_pow_coprime_of_ne {p q e d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Nat.Coprime (p ^ e) (q ^ d) := by
  have hpq' : Nat.Coprime p q := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    have hqp : q = p := (hq.dvd_iff_eq hp.ne_one).mp hdvd
    exact hpq hqp.symm
  exact Nat.Coprime.pow e d hpq'

lemma BFPhi_eq_iff_modEq (Q : ℕ) (hQne : Q ≠ 0) (n m : ℕ) :
    BFPhi Q n = BFPhi Q m ↔ n ≡ m [MOD Q] := by
  constructor
  · intro h
    have hres : n ≡ m [MOD ∏ p ∈ Q.primeFactors, p ^ Q.factorization p] := by
      apply modEq_prod_of_coprime
      · intro p hp q hq hpq
        exact prime_pow_coprime_of_ne (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq) hpq
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hdig : ∀ j < Q.factorization p, n / p ^ j % p = m / p ^ j % p := by
          intro j hj
          have hc := congrFun h ⟨⟨p, hp⟩, ⟨j, hj⟩⟩
          have hval := congrArg Fin.val hc
          simpa [BFPhi, BFDigit] using hval
        exact (digits_eq_iff_mod_eq p hpp (Q.factorization p) n m).mp hdig
    have hprod : ∏ p ∈ Q.primeFactors, p ^ Q.factorization p = Q :=
      (eq_prod_primeFactors_pow hQne).symm
    rwa [hprod] at hres
  · intro hmod
    funext c
    let p := c.1.1
    have hpp := Nat.prime_of_mem_primeFactors c.1.2
    have hpe : p ^ Q.factorization p ∣ Q :=
      (hpp.pow_dvd_iff_le_factorization hQne).mpr le_rfl
    have hmodpe : n ≡ m [MOD p ^ Q.factorization p] := Nat.ModEq.of_dvd hpe hmod
    have hdig := (digits_eq_iff_mod_eq p hpp (Q.factorization p) n m).mpr (by exact hmodpe)
    have hval : n / p ^ c.2.1 % p = m / p ^ c.2.1 % p := hdig c.2.1 c.2.isLt
    apply Fin.ext
    simpa [BFPhi, BFDigit, p] using hval

lemma modEq_of_digits_eq_on (Q m b n : ℕ) (hQne : Q ≠ 0) (hm0 : m ≠ 0) (hmQ : m ∣ Q)
    (h : ∀ c : BFCoord Q, c.2.1 < m.factorization c.1.1 → BFPhi Q n c = BFPhi Q b c) :
    n ≡ b [MOD m] := by
  classical
  have hsub : m.primeFactors ⊆ Q.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hmQ, hQne⟩
  have hle : ∀ p, m.factorization p ≤ Q.factorization p := fun p =>
    (Nat.factorization_le_iff_dvd hm0 hQne).mpr hmQ p
  have hres : n ≡ b [MOD ∏ p ∈ m.primeFactors, p ^ m.factorization p] := by
    apply modEq_prod_of_coprime
    · intro p hp q hq hpq
      exact prime_pow_coprime_of_ne (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq) hpq
    · intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpQ : p ∈ Q.primeFactors := hsub hp
      have hdig : ∀ j < m.factorization p, n / p ^ j % p = b / p ^ j % p := by
        intro j hj
        have hjQ : j < Q.factorization p := lt_of_lt_of_le hj (hle p)
        have hc := h ⟨⟨p, hpQ⟩, ⟨j, hjQ⟩⟩ hj
        have hval := congrArg Fin.val hc
        simpa [BFPhi, BFDigit] using hval
      exact (digits_eq_iff_mod_eq p hpp (m.factorization p) n b).mp hdig
  have hprod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    (eq_prod_primeFactors_pow hm0).symm
  rwa [hprod] at hres

def BFSubcube (Q m b : ℕ) : Subcube (BFCoord Q) (BFS Q) where
  F := Finset.univ.filter (fun c : BFCoord Q => c.2.1 < m.factorization c.1.1)
  v c _ := BFPhi Q b c

lemma BFSubcube_mem_points_iff (Q m b n : ℕ) (hQne : Q ≠ 0) (hm0 : m ≠ 0) (hmQ : m ∣ Q) :
    BFPhi Q n ∈ (BFSubcube Q m b).points ↔ n ≡ b [MOD m] := by
  rw [mem_points_iff]
  constructor
  · intro h
    apply modEq_of_digits_eq_on Q m b n hQne hm0 hmQ
    intro c hc
    exact h c (by simp [BFSubcube, hc])
  · intro hmod c hc
    have hc' : c.2.1 < m.factorization c.1.1 := by simpa [BFSubcube] using hc
    have hpp := Nat.prime_of_mem_primeFactors c.1.2
    have hpe_m : c.1.1 ^ m.factorization c.1.1 ∣ m :=
      (hpp.pow_dvd_iff_le_factorization hm0).mpr le_rfl
    have hpe_Q : c.1.1 ^ m.factorization c.1.1 ∣ Q := hpe_m.trans hmQ
    have hmodpe : n ≡ b [MOD c.1.1 ^ m.factorization c.1.1] := Nat.ModEq.of_dvd hpe_m hmod
    have hdig := (digits_eq_iff_mod_eq c.1.1 hpp (m.factorization c.1.1) n b).mpr (by exact hmodpe)
    have hval : n / c.1.1 ^ c.2.1 % c.1.1 = b / c.1.1 ^ c.2.1 % c.1.1 := hdig c.2.1 hc'
    apply Fin.ext
    simpa [BFPhi, BFDigit] using hval

lemma exists_prime_pow_dvd_of_dvd_lcm {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ}
    (hf : ∀ i ∈ s, f i ≠ 0) {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : p ^ e ∣ s.lcm f) : ∃ i ∈ s, p ^ e ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.lcm_empty] at h
      have hle : p ^ e ≤ 1 := Nat.le_of_dvd (by norm_num) h
      have hgt : 1 < p ^ e := Nat.one_lt_pow (Nat.ne_of_gt he) hp.one_lt
      omega
  | insert a s ha ih =>
      rw [Finset.lcm_insert] at h
      have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hLs : s.lcm f ≠ 0 := by
        rw [Finset.lcm_ne_zero_iff]
        exact hfs
      have hle : e ≤ (Nat.lcm (f a) (s.lcm f)).factorization p :=
        (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hfa hLs)).mp (by simpa using h)
      rw [Nat.factorization_lcm hfa hLs, Finsupp.sup_apply, le_max_iff] at hle
      rcases hle with hle | hle
      · exact ⟨a, Finset.mem_insert_self a s,
          (hp.pow_dvd_iff_le_factorization hfa).mpr hle⟩
      · have hdivL : p ^ e ∣ s.lcm f :=
          (hp.pow_dvd_iff_le_factorization hLs).mpr hle
        obtain ⟨i, hi, hdiv⟩ := ih hfs hdivL
        exact ⟨i, Finset.mem_insert_of_mem hi, hdiv⟩
lemma BFPhi_surjective (Q : ℕ) (hQne : Q ≠ 0) :
    ∀ z : (c : BFCoord Q) → BFS Q c, ∃ n < Q, BFPhi Q n = z := by
  classical
  intro z
  let pidx := {p : ℕ // p ∈ Q.primeFactors}
  let N : pidx → ℕ := fun p =>
    ∑ j : Fin (Q.factorization p.1), (z ⟨p, j⟩).val * p.1 ^ j.1
  let Smod : pidx → ℕ := fun p => p.1 ^ Q.factorization p.1
  have hs : ∀ p ∈ (Finset.univ : Finset pidx), Smod p ≠ 0 := by
    intro p _
    dsimp [Smod]
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero
  have hpp : ((Finset.univ : Finset pidx) : Set pidx).Pairwise
      (Function.onFun Nat.Coprime Smod) := by
    intro p _ q _ hpq
    dsimp [Smod]
    exact prime_pow_coprime_of_ne (Nat.prime_of_mem_primeFactors p.2)
      (Nat.prime_of_mem_primeFactors q.2) (fun h => hpq (Subtype.ext h))
  let k := Nat.chineseRemainderOfFinset N Smod Finset.univ hs hpp
  have hklt_prod : k.1 < ∏ p : pidx, Smod p := by
    simpa using (Nat.chineseRemainderOfFinset_lt_prod N Smod (t := Finset.univ) hs hpp)
  have hprod_coe : (∏ p : pidx, Smod p) =
      ∏ p ∈ Q.primeFactors, p ^ Q.factorization p := by
    simpa only [Smod] using
      (Finset.prod_coe_sort Q.primeFactors (fun p => p ^ Q.factorization p))
  have hQprod : (∏ p : pidx, Smod p) = Q := by
    rw [hprod_coe, ← eq_prod_primeFactors_pow hQne]
  have hklt : k.1 < Q := lt_of_lt_of_eq hklt_prod hQprod
  refine ⟨k.1, hklt, ?_⟩
  funext c
  let p : pidx := c.1
  let e := Q.factorization p.1
  have hkp : k.1 ≡ N p [MOD p.1 ^ e] := k.2 p (Finset.mem_univ p)
  have hdig := (digits_eq_iff_mod_eq p.1 (Nat.prime_of_mem_primeFactors p.2) e k.1 (N p)).mpr
    (by exact hkp)
  have hval1 : k.1 / p.1 ^ c.2.1 % p.1 = N p / p.1 ^ c.2.1 % p.1 :=
    hdig c.2.1 c.2.isLt
  have hNdig : N p / p.1 ^ c.2.1 % p.1 = (z c).val := by
    have h := sum_fin_digits_digit p.1 (Nat.prime_of_mem_primeFactors p.2).pos
      (Q.factorization p.1) (fun j : Fin (Q.factorization p.1) => z ⟨p, j⟩) c.2
    simpa [N, p] using h
  apply Fin.ext
  simpa [BFPhi, BFDigit, p] using hval1.trans hNdig

lemma BFSubcube_eq_implies_m_eq (Q : ℕ) (hQne : Q ≠ 0) {m₁ m₂ b₁ b₂ : ℕ}
    (hm1 : m₁ ≠ 0) (hm2 : m₂ ≠ 0) (hmQ1 : m₁ ∣ Q) (hmQ2 : m₂ ∣ Q)
    (h : BFSubcube Q m₁ b₁ = BFSubcube Q m₂ b₂) : m₁ = m₂ := by
  by_contra hne
  have hfac : ∃ p, m₁.factorization p ≠ m₂.factorization p := by
    by_contra hnone
    push_neg at hnone
    exact hne (Nat.eq_of_factorization_eq hm1 hm2 hnone)
  obtain ⟨p, hpne⟩ := hfac
  have hF : (BFSubcube Q m₁ b₁).F = (BFSubcube Q m₂ b₂).F :=
    congrArg (fun H : Subcube (BFCoord Q) (BFS Q) => H.F) h
  rcases lt_or_gt_of_ne hpne with hlt | hgt
  · have hv2pos : 0 < m₂.factorization p := lt_of_le_of_lt (Nat.zero_le _) hlt
    have hpp : p.Prime := by
      by_contra hnp
      have hzero : m₂.factorization p = 0 := Nat.factorization_eq_zero_of_non_prime m₂ hnp
      omega
    have hpm2 : p ∣ m₂ := (hpp.dvd_iff_one_le_factorization hm2).mpr (by omega)
    have hpQ : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpm2.trans hmQ2, hQne⟩
    have hv2le : m₂.factorization p ≤ Q.factorization p :=
      (Nat.factorization_le_iff_dvd hm2 hQne).mpr hmQ2 p
    let c : BFCoord Q :=
      ⟨⟨p, hpQ⟩, ⟨m₁.factorization p, lt_of_lt_of_le hlt hv2le⟩⟩
    have hc2 : c ∈ (BFSubcube Q m₂ b₂).F := by simp [BFSubcube, c, hlt]
    have hc1 : c ∈ (BFSubcube Q m₁ b₁).F := by rw [hF]; exact hc2
    simp [BFSubcube, c] at hc1
  · have hv1pos : 0 < m₁.factorization p := lt_of_le_of_lt (Nat.zero_le _) hgt
    have hpp : p.Prime := by
      by_contra hnp
      have hzero : m₁.factorization p = 0 := Nat.factorization_eq_zero_of_non_prime m₁ hnp
      omega
    have hpm1 : p ∣ m₁ := (hpp.dvd_iff_one_le_factorization hm1).mpr (by omega)
    have hpQ : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpm1.trans hmQ1, hQne⟩
    have hv1le : m₁.factorization p ≤ Q.factorization p :=
      (Nat.factorization_le_iff_dvd hm1 hQne).mpr hmQ1 p
    let c : BFCoord Q :=
      ⟨⟨p, hpQ⟩, ⟨m₂.factorization p, lt_of_lt_of_le hgt hv1le⟩⟩
    have hc1 : c ∈ (BFSubcube Q m₁ b₁).F := by simp [BFSubcube, c, hgt]
    have hc2 : c ∈ (BFSubcube Q m₂ b₂).F := by rw [← hF]; exact hc1
    simp [BFSubcube, c] at hc2

lemma nat_modEq_iff_int_dvd_sub (m n b : ℕ) (a : ℤ)
    (hb : (m : ℤ) ∣ a - (b : ℤ)) :
    n ≡ b [MOD m] ↔ (m : ℤ) ∣ (n : ℤ) - a := by
  constructor
  · intro h
    have h1 : (m : ℤ) ∣ (b : ℤ) - (n : ℤ) := h.dvd
    have h2 : (m : ℤ) ∣ (a - (b : ℤ)) + ((b : ℤ) - (n : ℤ)) := dvd_add hb h1
    have h3 : (a - (b : ℤ)) + ((b : ℤ) - (n : ℤ)) = a - (n : ℤ) := by ring
    have h4 : (m : ℤ) ∣ a - (n : ℤ) := by simpa [h3] using h2
    rw [← Int.dvd_neg]
    simpa using h4
  · intro h
    have h1 : (m : ℤ) ∣ a - (n : ℤ) := by
      rw [← Int.dvd_neg]
      simpa using h
    have h2 : (m : ℤ) ∣ (a - (n : ℤ)) - (a - (b : ℤ)) := dvd_sub h1 hb
    have h3 : (a - (n : ℤ)) - (a - (b : ℤ)) = (b : ℤ) - (n : ℤ) := by ring
    rw [Nat.modEq_iff_dvd]
    simpa [h3] using h2

lemma BFSubcube_F_nonempty (Q m b : ℕ) (hQne : Q ≠ 0) (hm1 : 1 < m) (hmQ : m ∣ Q) :
    (BFSubcube Q m b).F.Nonempty := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨p, hpp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hpQ : p ∈ Q.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hpp, hpm.trans hmQ, hQne⟩
  have hle : m.factorization p ≤ Q.factorization p :=
    (Nat.factorization_le_iff_dvd hm0 hQne).mpr hmQ p
  have hpos : 0 < m.factorization p := (hpp.dvd_iff_one_le_factorization hm0).mp hpm
  refine ⟨⟨⟨p, hpQ⟩, ⟨0, lt_of_lt_of_le hpos hle⟩⟩, ?_⟩
  simp [BFSubcube, hpos]
theorem bf_inequality
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) (a : ι → ℤ)
    (hm1 : ∀ i, 1 < m i) (hodd : ∀ i, Odd (m i)) (hinj : Function.Injective m)
    (hcov : ∀ x : ℤ, ∃ i, (m i : ℤ) ∣ (x - a i))
    (hmin : ∀ i, ¬ ∀ x : ℤ, ∃ j, j ≠ i ∧ (m j : ℤ) ∣ (x - a j)) :
    1 + bfCost (Finset.univ.lcm m) ≤ Fintype.card ι := by
  classical
  let Q := Finset.univ.lcm m
  have hmne : ∀ i, m i ≠ 0 := fun i => by have := hm1 i; omega
  have hQne : Q ≠ 0 := by
    change Finset.univ.lcm m ≠ 0
    rw [Finset.lcm_ne_zero_iff]
    exact fun i _ => hmne i
  have hQpos : 0 < Q := Nat.pos_of_ne_zero hQne
  have hmiQ : ∀ i, m i ∣ Q := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  let b : ι → ℕ := fun i => (a i % (Q : ℤ)).toNat
  let H : ι → Subcube (BFCoord Q) (BFS Q) := fun i => BFSubcube Q (m i) (b i)
  have hb_eq : ∀ i, (b i : ℤ) = a i % (Q : ℤ) := by
    intro i
    dsimp [b]
    exact Int.toNat_of_nonneg (Int.emod_nonneg (a i) (by exact_mod_cast hQne))
  have hb_mod : ∀ i, (Q : ℤ) ∣ a i - (b i : ℤ) := by
    intro i
    refine ⟨a i / (Q : ℤ), ?_⟩
    rw [hb_eq i]
    have hdecomp := Int.ediv_add_emod (a i) (Q : ℤ)
    linarith
  have hmem_iff : ∀ n i, BFPhi Q n ∈ (H i).points ↔ (m i : ℤ) ∣ (n : ℤ) - a i := by
    intro n i
    change BFPhi Q n ∈ (BFSubcube Q (m i) (b i)).points ↔ (m i : ℤ) ∣ (n : ℤ) - a i
    rw [BFSubcube_mem_points_iff Q (m i) (b i) n hQne (hmne i) (hmiQ i)]
    apply nat_modEq_iff_int_dvd_sub
    exact (Int.natCast_dvd_natCast.mpr (hmiQ i)).trans (hb_mod i)
  have hHinj : Function.Injective H := by
    intro i j hij
    change BFSubcube Q (m i) (b i) = BFSubcube Q (m j) (b j) at hij
    have hmi_eq : m i = m j :=
      BFSubcube_eq_implies_m_eq Q hQne (hmne i) (hmne j) (hmiQ i) (hmiQ j) hij
    exact hinj hmi_eq
  let A : Finset (Subcube (BFCoord Q) (BFS Q)) := Finset.univ.image H
  have hAcard : A.card = Fintype.card ι := by
    have h := Finset.card_image_of_injective (s := (Finset.univ : Finset ι)) hHinj
    simpa [A] using h
  have hAcover : IsCover A := by
    intro z
    obtain ⟨n, _hnQ, hnz⟩ := BFPhi_surjective Q hQne z
    obtain ⟨i, hi⟩ := hcov (n : ℤ)
    refine ⟨H i, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · rw [← hnz]
      exact (hmem_iff n i).mpr hi
  have hAmin : IsMinimalCover A := by
    refine ⟨hAcover, ?_⟩
    intro H0 hH0A
    change H0 ∈ Finset.univ.image H at hH0A
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH0A
    intro hcovErase
    have hnot := hmin i
    rw [not_forall] at hnot
    obtain ⟨x, hx⟩ := hnot
    obtain ⟨j0, hj0⟩ := hcov x
    have hj0i : j0 = i := by
      by_contra hne
      exact hx ⟨j0, hne, hj0⟩
    subst j0
    have hxi : (m i : ℤ) ∣ x - a i := hj0
    have hxnot : ∀ j, j ≠ i → ¬ (m j : ℤ) ∣ x - a j := by
      intro j hji hdiv
      exact hx ⟨j, hji, hdiv⟩
    let n : ℕ := (x % (Q : ℤ)).toNat
    have hn_eq : (n : ℤ) = x % (Q : ℤ) := by
      dsimp [n]
      exact Int.toNat_of_nonneg (Int.emod_nonneg x (by exact_mod_cast hQne))
    have hxQ : (Q : ℤ) ∣ x - (n : ℤ) := by
      refine ⟨x / (Q : ℤ), ?_⟩
      rw [hn_eq]
      have hdecomp := Int.ediv_add_emod x (Q : ℤ)
      linarith
    have hx_m : ∀ j, (m j : ℤ) ∣ x - (n : ℤ) := by
      intro j
      exact (Int.natCast_dvd_natCast.mpr (hmiQ j)).trans hxQ
    have hni : (m i : ℤ) ∣ (n : ℤ) - a i := by
      have hsub := dvd_sub hxi (hx_m i)
      have heq : (x - a i) - (x - (n : ℤ)) = (n : ℤ) - a i := by ring
      rwa [heq] at hsub
    have hnmem : BFPhi Q n ∈ (H i).points := (hmem_iff n i).mpr hni
    obtain ⟨Hj, hjErase, hjn⟩ := hcovErase (BFPhi Q n)
    have hj_info := Finset.mem_erase.mp hjErase
    have hHj_ne : Hj ≠ H i := hj_info.1
    have hHjA : Hj ∈ A := hj_info.2
    change Hj ∈ Finset.univ.image H at hHjA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hHjA
    have hji : j ≠ i := by
      intro hji
      exact hHj_ne (by rw [hji])
    have hnj : (m j : ℤ) ∣ (n : ℤ) - a j := (hmem_iff n j).mp hjn
    have hxj : (m j : ℤ) ∣ x - a j := by
      have hadd := dvd_add hnj (hx_m j)
      have heq : ((n : ℤ) - a j) + (x - (n : ℤ)) = x - a j := by ring
      rwa [heq] at hadd
    exact hxnot j hji hxj
  have hQgt1 : 1 < Q := by
    obtain ⟨i0, _⟩ := hcov 0
    exact lt_of_lt_of_le (hm1 i0) (Nat.le_of_dvd hQpos (hmiQ i0))
  have hcoord_nonempty : Nonempty (BFCoord Q) := by
    obtain ⟨p, hpp, hpQ⟩ := Nat.exists_prime_and_dvd (by omega : Q ≠ 1)
    have hmem : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, hpQ, hQne⟩
    have he : 0 < Q.factorization p := by
      have := (hpp.dvd_iff_one_le_factorization hQne).mp hpQ
      omega
    exact ⟨⟨⟨p, hmem⟩, ⟨0, he⟩⟩⟩
  have hfixed : fixedCoords A = Finset.univ := by
    ext c
    constructor
    · intro _
      exact Finset.mem_univ c
    · intro _
      have hpp := Nat.prime_of_mem_primeFactors c.1.2
      have hpQdiv := Nat.dvd_of_mem_primeFactors c.1.2
      have hepos : 0 < Q.factorization c.1.1 := by
        have := (hpp.dvd_iff_one_le_factorization hQne).mp hpQdiv
        omega
      have hpowdvd : c.1.1 ^ Q.factorization c.1.1 ∣ Q :=
        (hpp.pow_dvd_iff_le_factorization hQne).mpr le_rfl
      have hpowdvd_lcm : c.1.1 ^ Q.factorization c.1.1 ∣ Finset.univ.lcm m := by
        simpa [Q] using hpowdvd
      obtain ⟨i, _, hdivmi⟩ := exists_prime_pow_dvd_of_dvd_lcm
        (s := (Finset.univ : Finset ι)) (f := m) (fun i _ => hmne i) hpp hepos hpowdvd_lcm
      have hle : Q.factorization c.1.1 ≤ (m i).factorization c.1.1 :=
        (hpp.pow_dvd_iff_le_factorization (hmne i)).mp hdivmi
      have hcF : c ∈ (H i).F := by
        simp [H, BFSubcube, lt_of_lt_of_le c.2.isLt hle]
      exact Finset.mem_biUnion.mpr
        ⟨H i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hcF⟩
  obtain ⟨c0⟩ := hcoord_nonempty
  have hfixed_nonempty : (fixedCoords A).Nonempty := by
    rw [hfixed]
    exact ⟨c0, Finset.mem_univ c0⟩
  have hI : (∅ : Finset (BFCoord Q)) ⊂ fixedCoords A :=
    Finset.empty_ssubset.mpr hfixed_nonempty
  have hsimpson := simpson_geometric A hAmin (∅ : Finset (BFCoord Q)) hI
  have hleft : (∑ i ∈ fixedCoords A \ (∅ : Finset (BFCoord Q)),
      (Fintype.card (BFS Q i) - 1)) = bfCost Q := by
    rw [Finset.sdiff_empty, hfixed]
    change (∑ i : BFCoord Q, (Fintype.card (BFS Q i) - 1)) = bfCost Q
    calc
      (∑ i : BFCoord Q, (Fintype.card (BFS Q i) - 1))
          = ∑ i : BFCoord Q, (i.1.1 - 1) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [show Fintype.card (BFS Q i) = i.1.1 from Fintype.card_fin _]
      _ = ∑ p : {p : ℕ // p ∈ Q.primeFactors},
              ∑ j : Fin (Q.factorization p.1), (p.1 - 1) := by
            rw [Fintype.sum_sigma]
      _ = ∑ p : {p : ℕ // p ∈ Q.primeFactors},
              Q.factorization p.1 * (p.1 - 1) := by
            apply Finset.sum_congr rfl
            intro p _
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ p ∈ Q.primeFactors, Q.factorization p * (p - 1) := by
            simpa using (Finset.sum_coe_sort Q.primeFactors
              (fun p => Q.factorization p * (p - 1)))
      _ = bfCost Q := rfl
  have hfilterA : A.filter (fun H => ¬ H.F ⊆ (∅ : Finset (BFCoord Q))) = A := by
    apply Finset.filter_true_of_mem
    intro H0 hH0
    change H0 ∈ Finset.univ.image H at hH0
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH0
    change ¬ (BFSubcube Q (m i) (b i)).F ⊆ (∅ : Finset (BFCoord Q))
    intro hsub
    have hne := BFSubcube_F_nonempty Q (m i) (b i) hQne (hm1 i) (hmiQ i)
    have hemp : (BFSubcube Q (m i) (b i)).F = ∅ := Finset.subset_empty.mp hsub
    rw [hemp] at hne
    exact Finset.not_nonempty_empty hne
  have hright : (A.filter (fun H => ¬ H.F ⊆ (∅ : Finset (BFCoord Q)))).card = Fintype.card ι := by
    rw [hfilterA, hAcard]
  have hfin : bfCost Q + 1 ≤ Fintype.card ι := by
    rw [← hleft, ← hright]
    exact hsimpson
  change 1 + bfCost Q ≤ Fintype.card ι
  omega

#print axioms bf_inequality
end Erdos7
