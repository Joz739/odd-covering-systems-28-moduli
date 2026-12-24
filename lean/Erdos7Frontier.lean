import Mathlib
import Erdos7BFConditional

open Finset

namespace Erdos7

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def genExps : List ℕ → ℕ → List (List ℕ)
  | [], _ => [[]]
  | p :: ps, c =>
      (List.range (c / (p - 1) + 1)).flatMap (fun e =>
        (genExps ps (c - e * (p - 1))).map (fun es => e :: es))

def evalExps : List ℕ → List ℕ → ℕ
  | [], _ => 1
  | p :: ps, e :: es => p ^ e * evalExps ps es
  | _ :: _, [] => 1

def expsCost : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | p :: ps, e :: es => e * (p - 1) + expsCost ps es
  | _ :: _, [] => 0

def expsTau : List ℕ → ℕ
  | [] => 1
  | e :: es => (e + 1) * expsTau es

def expsOmega : List ℕ → ℕ
  | [] => 0
  | e :: es => (if e = 0 then 0 else 1) + expsOmega es

lemma bfCost_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bfCost (a * b) = bfCost a + bfCost b := by
  have hsum : ∀ n : ℕ, (∑ p ∈ n.primeFactors, n.factorization p * (p - 1))
      = n.factorization.sum (fun p e => e * (p - 1)) := by
    intro n
    rw [Finsupp.sum, Nat.support_factorization]
  unfold bfCost
  rw [hsum (a * b), hsum a, hsum b, Nat.factorization_mul ha hb]
  rw [Finsupp.sum_add_index (h_zero := fun p hp => by simp)
    (h_add := fun p hp b1 b2 => by simp [add_mul])]

lemma bfCost_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    bfCost (p ^ e) = e * (p - 1) := by
  cases e with
  | zero => simp [bfCost]
  | succ k =>
      unfold bfCost
      rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp]
      rw [Finset.sum_singleton, Nat.factorization_pow_self hp]

lemma evalExps_ne_zero (ps es : List ℕ) (hps : ∀ p ∈ ps, p.Prime) :
    evalExps ps es ≠ 0 := by
  induction ps generalizing es with
  | nil => simp [evalExps]
  | cons p ps ih =>
      cases es with
      | nil => simp [evalExps]
      | cons e es =>
          have hp : p.Prime := hps p (by simp)
          have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
          simpa [evalExps] using mul_ne_zero (pow_ne_zero e hp.ne_zero) (ih es hps')

lemma bfCost_evalExps (ps es : List ℕ) (hps : ∀ p ∈ ps, p.Prime) :
    bfCost (evalExps ps es) = expsCost ps es := by
  induction ps generalizing es with
  | nil => cases es <;> simp [evalExps, expsCost, bfCost]
  | cons p ps ih =>
      cases es with
      | nil => simp [evalExps, expsCost, bfCost]
      | cons e es =>
          have hp : p.Prime := hps p (by simp)
          have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
          have hne := evalExps_ne_zero ps es hps'
          rw [show evalExps (p :: ps) (e :: es) = p ^ e * evalExps ps es from by simp [evalExps]]
          rw [bfCost_mul (pow_ne_zero e hp.ne_zero) hne, bfCost_prime_pow hp, ih es hps']
          simp [expsCost]

lemma primeFactors_evalExps_subset (ps es : List ℕ) (hps : ∀ p ∈ ps, p.Prime) :
    (evalExps ps es).primeFactors ⊆ ps.toFinset := by
  induction ps generalizing es with
  | nil => cases es <;> simp [evalExps]
  | cons p ps ih =>
      cases es with
      | nil => simp [evalExps]
      | cons e es =>
          have hp : p.Prime := hps p (by simp)
          have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
          have hne := evalExps_ne_zero ps es hps'
          have hsub := ih es hps'
          have hpowsub : (p ^ e).primeFactors ⊆ {p} := by
            cases e with
            | zero => simp
            | succ k => rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp]
          rw [show evalExps (p :: ps) (e :: es) = p ^ e * evalExps ps es from by simp [evalExps]]
          rw [Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hne]
          intro q hq
          rw [Finset.mem_union] at hq
          rcases hq with hq | hq
          · have hq' := hpowsub hq
            rw [Finset.mem_singleton] at hq'
            subst hq'
            simp
          · have hq' : q ∈ ps.toFinset := hsub hq
            rw [List.mem_toFinset] at hq' ⊢
            exact List.mem_cons_of_mem p hq'

lemma card_primeFactors_evalExps (ps es : List ℕ)
    (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (hlen : es.length = ps.length) :
    (evalExps ps es).primeFactors.card = expsOmega es := by
  induction ps generalizing es with
  | nil =>
      have hes : es = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst hes
      simp [evalExps, expsOmega]
  | cons p ps ih =>
      have hp : p.Prime := hps p (by simp)
      have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
      have hnd' : ps.Nodup := (List.nodup_cons.mp hnd).2
      have hpnotmem : p ∉ ps := (List.nodup_cons.mp hnd).1
      cases es with
      | nil => simp at hlen
      | cons e es =>
          have hlen' : es.length = ps.length := by simpa using hlen
          have hne := evalExps_ne_zero ps es hps'
          have hsub := primeFactors_evalExps_subset ps es hps'
          have hpnot : p ∉ (evalExps ps es).primeFactors := by
            intro h
            have h' := hsub h
            rw [List.mem_toFinset] at h'
            exact hpnotmem h'
          have hdisj : Disjoint (p ^ e).primeFactors (evalExps ps es).primeFactors := by
            by_cases he : e = 0
            · simp [he]
            · rw [Nat.primeFactors_prime_pow he hp]
              simp [hpnot]
          rw [show evalExps (p :: ps) (e :: es) = p ^ e * evalExps ps es from by simp [evalExps]]
          rw [Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) hne]
          rw [Finset.card_union_of_disjoint hdisj]
          have hcardpow : (p ^ e).primeFactors.card = (if e = 0 then 0 else 1) := by
            by_cases he : e = 0
            · simp [he]
            · rw [Nat.primeFactors_prime_pow he hp]
              simp [he]
          rw [hcardpow, ih es hps' hnd' hlen']
          simp [expsOmega]

lemma card_divisors_evalExps (ps es : List ℕ)
    (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (hlen : es.length = ps.length) :
    (Nat.divisors (evalExps ps es)).card = expsTau es := by
  induction ps generalizing es with
  | nil =>
      have hes : es = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst hes
      simp [evalExps, expsTau]
  | cons p ps ih =>
      have hp : p.Prime := hps p (by simp)
      have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
      have hnd' : ps.Nodup := (List.nodup_cons.mp hnd).2
      have hpnotmem : p ∉ ps := (List.nodup_cons.mp hnd).1
      cases es with
      | nil => simp at hlen
      | cons e es =>
          have hlen' : es.length = ps.length := by simpa using hlen
          have hne := evalExps_ne_zero ps es hps'
          have hsub := primeFactors_evalExps_subset ps es hps'
          have hpnotdvd : ¬ p ∣ evalExps ps es := by
            intro hd
            have hmem : p ∈ (evalExps ps es).primeFactors :=
              (Nat.mem_primeFactors_of_ne_zero hne).mpr ⟨hp, hd⟩
            have h' := hsub hmem
            rw [List.mem_toFinset] at h'
            exact hpnotmem h'
          have hcop : Nat.Coprime (p ^ e) (evalExps ps es) := by
            have hcp : Nat.Coprime (evalExps ps es) (p ^ e) := hp.coprime_pow_of_not_dvd hpnotdvd
            exact hcp.symm
          rw [show evalExps (p :: ps) (e :: es) = p ^ e * evalExps ps es from by simp [evalExps]]
          rw [Nat.Coprime.card_divisors_mul hcop]
          have hcardpow : (Nat.divisors (p ^ e)).card = e + 1 := by
            rw [Nat.divisors_prime_pow hp]
            simp
          rw [hcardpow, ih es hps' hnd' hlen']
          simp [expsTau]

lemma bfCost_eq_add_ordCompl (Q p : ℕ) (hQ : Q ≠ 0) :
    bfCost Q = Q.factorization p * (p - 1) + bfCost (ordCompl[p] Q) := by
  by_cases hp : p.Prime
  · have hQ' : ordCompl[p] Q ≠ 0 := Nat.ne_of_gt (Nat.ordCompl_pos p hQ)
    have hpow : p ^ Q.factorization p ≠ 0 := pow_ne_zero _ hp.ne_zero
    calc
      bfCost Q = bfCost (p ^ Q.factorization p * ordCompl[p] Q) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self Q p]
      _ = bfCost (p ^ Q.factorization p) + bfCost (ordCompl[p] Q) :=
        bfCost_mul hpow hQ'
      _ = Q.factorization p * (p - 1) + bfCost (ordCompl[p] Q) := by
        rw [bfCost_prime_pow hp]
  · have he : Q.factorization p = 0 := Nat.factorization_eq_zero_of_non_prime Q hp
    simp [he]

lemma genExps_complete (ps : List ℕ) : ∀ (c Q : ℕ), Q ≠ 0 →
    (∀ p ∈ Q.primeFactors, p ∈ ps) → bfCost Q ≤ c →
    ∃ es ∈ genExps ps c, evalExps ps es = Q := by
  induction ps with
  | nil =>
      intro c Q hQ hsub hc
      have hempty : Q.primeFactors = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        have := hsub p hp
        simp at this
      have hQ1 : Q = 1 := by
        rcases Nat.primeFactors_eq_empty.mp hempty with h | h
        · exact absurd h hQ
        · exact h
      exact ⟨[], by simp [genExps], by simp [evalExps, hQ1]⟩
  | cons p ps ih =>
      intro c Q hQ hsub hc
      let e : ℕ := Q.factorization p
      let Q' : ℕ := ordCompl[p] Q
      have hQ'ne : Q' ≠ 0 := Nat.ne_of_gt (Nat.ordCompl_pos p hQ)
      have hdecomp : p ^ e * Q' = Q := by
        dsimp [e, Q']
        exact Nat.ordProj_mul_ordCompl_eq_self Q p
      have hcost_eq : bfCost Q = e * (p - 1) + bfCost Q' := by
        dsimp [e, Q']
        exact bfCost_eq_add_ordCompl Q p hQ
      have hmul : e * (p - 1) ≤ c := by omega
      have hcost' : bfCost Q' ≤ c - e * (p - 1) := by omega
      have hsub' : ∀ q ∈ Q'.primeFactors, q ∈ ps := by
        intro q hq
        have hmem : q ∈ (Q'.factorization).support := by
          rwa [Nat.support_factorization]
        have hfac : Q'.factorization = Q.factorization.erase p := by
          dsimp [Q']
          exact Nat.factorization_ordCompl Q p
        rw [hfac] at hmem
        have hqp : q ≠ p := by
          intro hqp
          subst hqp
          simp at hmem
        have hval : Q.factorization q ≠ 0 := by
          simpa [Finsupp.erase_ne hqp] using Finsupp.mem_support_iff.mp hmem
        have hqQ : q ∈ Q.primeFactors := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff]
          exact hval
        have hmemlist := hsub q hqQ
        rw [List.mem_cons] at hmemlist
        rcases hmemlist with h | h
        · exact absurd h hqp
        · exact h
      have hdiv : e ≤ c / (p - 1) := by
        by_cases hb : p - 1 = 0
        · have hp1 : p ≤ 1 := by omega
          have hnp : ¬ p.Prime := by
            intro hp
            have := hp.two_le
            omega
          have he0 : e = 0 := by
            dsimp [e]
            exact Nat.factorization_eq_zero_of_non_prime Q hnp
          simp [hb, he0]
        · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hb)).mpr hmul
      obtain ⟨es, hes, hesval⟩ := ih (c - e * (p - 1)) Q' hQ'ne hsub' hcost'
      refine ⟨e :: es, ?_, ?_⟩
      · rw [genExps]
        simp only [List.mem_flatMap, List.mem_map]
        exact ⟨e, List.mem_range.mpr (Nat.lt_succ_of_le hdiv), es, hes, rfl⟩
      · rw [show evalExps (p :: ps) (e :: es) = p ^ e * evalExps ps es from by simp [evalExps],
          hesval, hdecomp]

def primeList : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23]

def candList : List ℕ :=
  [2835, 4725, 6615, 7875, 8505, 10395, 11025, 14175, 19845, 22275, 23625, 25515,
   33075, 39375, 40095, 42525, 59535, 70875, 76545, 127575, 229635]

def goodExps (ps es : List ℕ) : Bool :=
  decide (3 ≤ expsOmega es) && decide (945 ≤ evalExps ps es) &&
    decide (expsCost ps es ≤ 26) && decide (expsCost ps es + 2 ≤ expsTau es)

lemma primeList_prime : ∀ p ∈ primeList, p.Prime := by decide

lemma primeList_nodup : primeList.Nodup := by decide

lemma mem_primeList_of_prime_le (p : ℕ) (hp : p.Prime) (hp27 : p ≤ 27) (hp2 : p ≠ 2) :
    p ∈ primeList := by
  have hlt : p < 28 := by omega
  have h : ∀ q : Fin 28, q.val.Prime → q.val ≠ 2 → q.val ∈ primeList := by decide
  simpa [primeList] using h ⟨p, hlt⟩ hp hp2

lemma length_mem_genExps : ∀ (ps : List ℕ) (c : ℕ) (es : List ℕ),
    es ∈ genExps ps c → es.length = ps.length := by
  intro ps
  induction ps with
  | nil =>
      intro c es h
      simp [genExps] at h
      simp [h]
  | cons p ps ih =>
      intro c es h
      rw [genExps] at h
      simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨e, he, es', hes', rfl⟩ := h
      simpa using ih (c - e * (p - 1)) es' hes'

lemma frontier_check_all :
    (((genExps primeList 26).filter (goodExps primeList)).map (evalExps primeList)).all
      (fun x => candList.contains x) = true := by
  decide

theorem frontier_enum {Q : ℕ} (hodd : Odd Q) (hω : 3 ≤ Q.primeFactors.card)
    (hQ : 945 ≤ Q) (hc : bfCost Q ≤ 26) (hτ : bfCost Q + 2 ≤ (Nat.divisors Q).card) :
    Q ∈ candList := by
  have hQne : Q ≠ 0 := by omega
  have hsub : ∀ p ∈ Q.primeFactors, p ∈ primeList := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ Q := Nat.dvd_of_mem_primeFactors hp
    have hpod : Odd p := Odd.of_dvd_nat hodd hdvd
    have hpos : 1 ≤ Q.factorization p := (hpp.dvd_iff_one_le_factorization hQne).mp hdvd
    have hterm : Q.factorization p * (p - 1) ≤ bfCost Q := by
      unfold bfCost
      exact Finset.single_le_sum (f := fun q => Q.factorization q * (q - 1))
        (fun q hq => Nat.zero_le _) hp
    have hpminus : p - 1 ≤ Q.factorization p * (p - 1) := by
      calc p - 1 = 1 * (p - 1) := by ring
        _ ≤ Q.factorization p * (p - 1) := Nat.mul_le_mul_right _ hpos
    have hp27 : p ≤ 27 := by omega
    have hp2 : p ≠ 2 := by
      intro h
      subst h
      rcases hpod with ⟨k, hk⟩
      omega
    exact mem_primeList_of_prime_le p hpp hp27 hp2
  obtain ⟨es, hes, hesval⟩ := genExps_complete primeList 26 Q hQne hsub hc
  have hlen : es.length = primeList.length := length_mem_genExps primeList 26 es hes
  have hps : ∀ p ∈ primeList, p.Prime := primeList_prime
  have hnd : primeList.Nodup := primeList_nodup
  have hω' : 3 ≤ expsOmega es := by
    rw [← card_primeFactors_evalExps primeList es hps hnd hlen]
    simpa [hesval] using hω
  have hQ' : 945 ≤ evalExps primeList es := by simpa [hesval] using hQ
  have hc' : expsCost primeList es ≤ 26 := by
    rw [← bfCost_evalExps primeList es hps]
    simpa [hesval] using hc
  have hτ' : expsCost primeList es + 2 ≤ expsTau es := by
    rw [← bfCost_evalExps primeList es hps, ← card_divisors_evalExps primeList es hps hnd hlen]
    simpa [hesval] using hτ
  have hgood : goodExps primeList es = true := by
    simp [goodExps, hω', hQ', hc', hτ']
  have hmemfilter : es ∈ (genExps primeList 26).filter (goodExps primeList) := by
    rw [List.mem_filter]
    exact ⟨hes, hgood⟩
  have hmemmap : evalExps primeList es ∈
      ((genExps primeList 26).filter (goodExps primeList)).map (evalExps primeList) :=
    List.mem_map.mpr ⟨es, hmemfilter, rfl⟩
  have hall := frontier_check_all
  rw [List.all_eq_true] at hall
  have hmemcand : evalExps primeList es ∈ candList := by
    have := hall (evalExps primeList es) hmemmap
    rwa [List.contains_iff_mem] at this
  simpa [hesval] using hmemcand

theorem cand_density {Q : ℕ} (hQ : Q ∈ candList) (hne : Q ≠ 10395) :
    (∑ d ∈ (Nat.divisors Q).filter (fun d => 1 < d ∧ d ≠ 3), Q / d) < Q := by
  simp [candList] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (2835 : ℕ) = 3^4 * 5 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (4725 : ℕ) = 3^3 * 5^2 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (6615 : ℕ) = 3^3 * 5 * 7^2 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (7875 : ℕ) = 3^2 * 5^3 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (8505 : ℕ) = 3^5 * 5 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · exact absurd rfl hne
  · rw [show (11025 : ℕ) = 3^2 * 5^2 * 7^2 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (14175 : ℕ) = 3^4 * 5^2 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (19845 : ℕ) = 3^4 * 5 * 7^2 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (22275 : ℕ) = 3^4 * 5^2 * 11 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (23625 : ℕ) = 3^3 * 5^3 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (25515 : ℕ) = 3^6 * 5 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (33075 : ℕ) = 3^3 * 5^2 * 7^2 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (39375 : ℕ) = 3^2 * 5^4 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (40095 : ℕ) = 3^6 * 5 * 11 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (42525 : ℕ) = 3^5 * 5^2 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (59535 : ℕ) = 3^5 * 5 * 7^2 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (70875 : ℕ) = 3^4 * 5^3 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (76545 : ℕ) = 3^7 * 5 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (127575 : ℕ) = 3^6 * 5^2 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (229635 : ℕ) = 3^8 * 5 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide

theorem cand_w3 {Q : ℕ} (hQ : Q ∈ candList) (hne : Q ≠ 10395) :
    (∑ d ∈ (Nat.divisors Q).filter (fun d => 1 < d ∧ d ≠ 3),
        (if 3 ∣ d then 3 * (Q / d) else 2 * (Q / d))) < 2 * Q := by
  simp [candList] at hQ
  rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (2835 : ℕ) = 3^4 * 5 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (4725 : ℕ) = 3^3 * 5^2 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (6615 : ℕ) = 3^3 * 5 * 7^2 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (7875 : ℕ) = 3^2 * 5^3 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (8505 : ℕ) = 3^5 * 5 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · exact absurd rfl hne
  · rw [show (11025 : ℕ) = 3^2 * 5^2 * 7^2 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (14175 : ℕ) = 3^4 * 5^2 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (19845 : ℕ) = 3^4 * 5 * 7^2 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (22275 : ℕ) = 3^4 * 5^2 * 11 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (23625 : ℕ) = 3^3 * 5^3 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (25515 : ℕ) = 3^6 * 5 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (33075 : ℕ) = 3^3 * 5^2 * 7^2 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (39375 : ℕ) = 3^2 * 5^4 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (40095 : ℕ) = 3^6 * 5 * 11 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (42525 : ℕ) = 3^5 * 5^2 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (59535 : ℕ) = 3^5 * 5 * 7^2 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (70875 : ℕ) = 3^4 * 5^3 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (76545 : ℕ) = 3^7 * 5 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (127575 : ℕ) = 3^6 * 5^2 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide
  · rw [show (229635 : ℕ) = 3^8 * 5 * 7 by norm_num, Nat.divisors_mul, Nat.divisors_mul]
    decide

theorem bfCost_10395 : bfCost 10395 = 26 := by
  have h : evalExps primeList [3, 1, 1, 1, 0, 0, 0, 0] = 10395 := by decide
  rw [← h, bfCost_evalExps primeList [3, 1, 1, 1, 0, 0, 0, 0] primeList_prime]
  decide

theorem divisors_card_10395 : (Nat.divisors 10395).card = 32 := by
  have h : evalExps primeList [3, 1, 1, 1, 0, 0, 0, 0] = 10395 := by decide
  rw [← h, card_divisors_evalExps primeList [3, 1, 1, 1, 0, 0, 0, 0] primeList_prime primeList_nodup (by decide)]
  decide

theorem dens10395 : (∑ d ∈ (Nat.divisors 10395).filter (fun d => 1 < d ∧ d ≠ 3), 10395 / d) < 10395 := by
  rw [show (10395 : ℕ) = 3^3 * 5 * 7 * 11 by norm_num,
    Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul]
  decide

#print axioms frontier_enum
#print axioms cand_density
#print axioms cand_w3

end Erdos7

