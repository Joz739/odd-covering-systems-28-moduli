import Mathlib
import Erdos7Main
import Erdos7BF
import Erdos7Frontier
import Erdos7FrontierCover
import Erdos7Cert10395

open Finset

namespace Erdos7

/-- **主定理**：若有限个同余类覆盖 `ℤ`，模数两两不同、全为奇数且大于 1，
则模数个数至少为 28。 -/
theorem odd_covering_card_ge_twenty_eight
    {ι : Type*} [Fintype ι] (m : ι → ℕ) (a : ι → ℤ)
    (hm1 : ∀ i, 1 < m i) (hodd : ∀ i, Odd (m i)) (hinj : Function.Injective m)
    (hcov : ∀ x : ℤ, ∃ i, (m i : ℤ) ∣ (x - a i)) :
    28 ≤ Fintype.card ι := by
  classical
  by_contra hlt
  push_neg at hlt
  have hlt27 : Fintype.card ι ≤ 27 := by omega
  -- (1) 抽取极小（inclusion-minimal）子覆盖
  let P : Finset ι → Prop := fun S => ∀ x : ℤ, ∃ i ∈ S, (m i : ℤ) ∣ (x - a i)
  have hPuniv : P Finset.univ := by
    intro x
    obtain ⟨i, hi⟩ := hcov x
    exact ⟨i, Finset.mem_univ i, hi⟩
  have hex : ∃ k : ℕ, ∃ S : Finset ι, S.card = k ∧ P S :=
    ⟨Finset.univ.card, Finset.univ, rfl, hPuniv⟩
  obtain ⟨S, hScard, hSP⟩ := Nat.find_spec hex
  have hSmin : ∀ i ∈ S, ¬ P (S.erase i) := by
    intro i hi hPi
    have hle := Nat.find_min' (p := fun k => ∃ T : Finset ι, T.card = k ∧ P T) hex (m := (S.erase i).card) ⟨S.erase i, rfl, hPi⟩
    rw [← hScard, Finset.card_erase_of_mem hi] at hle
    have hkpos : 0 < Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · exfalso
        have hSempty : S = ∅ := Finset.card_eq_zero.mp (by omega)
        have h := hSP 0
        rw [hSempty] at h
        simp at h
      · exact hpos
    omega
  -- (2) 把子覆盖作为子类型上的覆盖系
  let ι' := {i : ι // i ∈ S}
  let m' : ι' → ℕ := fun i => m i.1
  let a' : ι' → ℤ := fun i => a i.1
  have hm1' : ∀ i : ι', 1 < m' i := fun i => hm1 i.1
  have hodd' : ∀ i : ι', Odd (m' i) := fun i => hodd i.1
  have hinj' : Function.Injective m' := fun x y h => Subtype.ext (hinj h)
  have hcov' : ∀ x : ℤ, ∃ i : ι', (m' i : ℤ) ∣ (x - a' i) := by
    intro x
    obtain ⟨i, hiS, hi⟩ := hSP x
    exact ⟨⟨i, hiS⟩, hi⟩
  have hmin' : ∀ i : ι', ¬ ∀ x : ℤ, ∃ j : ι', j ≠ i ∧ (m' j : ℤ) ∣ (x - a' j) := by
    intro i hcontra
    apply hSmin i.1 i.2
    intro x
    obtain ⟨j, hjne, hj⟩ := hcontra x
    refine ⟨j.1, ?_, hj⟩
    rw [Finset.mem_erase]
    exact ⟨fun h => hjne (Subtype.ext h), j.2⟩
  have hcard' : Fintype.card ι' = S.card := Fintype.card_coe S
  -- (3) 算术 BF 桥
  have hbf := bf_inequality m' a' hm1' hodd' hinj' hcov' hmin'
  set Q := Finset.univ.lcm m' with hQdef
  have hle27 : Fintype.card ι' ≤ 27 := by
    rw [hcard']; exact le_trans (Finset.card_le_univ S) hlt27
  have hQodd : Odd Q := odd_lcm m' hodd'
  have homega : 3 ≤ Q.primeFactors.card :=
    odd_covering_omega_ge_three m' a' hm1' hodd' hinj' hcov'
  have hQ945 : 945 ≤ Q := odd_covering_lcm_ge_945 m' a' hm1' hodd' hinj' hcov'
  have hc26 : bfCost Q ≤ 26 := by omega
  have hQne : Q ≠ 0 := by omega
  have hτ : bfCost Q + 2 ≤ (Nat.divisors Q).card := by
    have himgsub : Finset.univ.image m' ⊆ (Nat.divisors Q).erase 1 := by
      intro d hd
      rw [Finset.mem_image] at hd
      obtain ⟨i, -, rfl⟩ := hd
      rw [Finset.mem_erase]
      refine ⟨?_, Nat.mem_divisors.mpr ⟨Finset.dvd_lcm (Finset.mem_univ i), ?_⟩⟩
      · have := hm1' i; omega
      · have := hm1' i; omega
    have h1mem : (1 : ℕ) ∈ Nat.divisors Q := by
      rw [Nat.mem_divisors]; exact ⟨one_dvd Q, hQne⟩
    have hcardimg : (Finset.univ.image m').card = Fintype.card ι' := by
      rw [Finset.card_image_of_injective _ hinj']
      simp
    have hle := Finset.card_le_card himgsub
    rw [hcardimg, Finset.card_erase_of_mem h1mem] at hle
    omega
  -- (4) 有限枚举：Q 属于 21 个候选
  have hfront : Q ∈ candList := frontier_enum hQodd homega hQ945 hc26 hτ
  -- (5) 两种收尾
  by_cases hQeq : Q = 10395
  · have hbfc : bfCost Q = 26 := by rw [hQeq]; exact bfCost_10395
    have hcard27 : Fintype.card ι' = 27 := by omega
    exact no_cover_10395 m' a' hm1' hinj' hcov' (by rw [← hQdef]; exact hQeq) hcard27
  · exact no_cover_of_candidate m' a' hm1' hodd' hinj' hcov' (by rw [← hQdef]; exact hfront) hQeq

#print axioms odd_covering_card_ge_twenty_eight

end Erdos7
