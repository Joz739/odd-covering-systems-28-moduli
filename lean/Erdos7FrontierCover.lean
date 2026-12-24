import Mathlib
import Erdos7Main
import Erdos7Frontier

open Finset

namespace Erdos7

/-- 覆盖级排除：若 `Q = lcm m ∈ candList` 且 `Q ≠ 10395`，则不存在这样的覆盖系。
证明：密度不等式 `1 ≤ ∑ 1/mᵢ` 加上 `∑_{d|Q, d>1, d≠3} 1/d < 1` 迫使 3 是模数；
平移使 3 的余类为 0 后，模 3 加权必要条件（r=1,2 两式相加）给出 `W ≥ 2`，
但 `W ≤ W_3^*(Q) < 2`，矛盾。 -/
theorem no_cover_of_candidate
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ) (a : ι → ℤ)
    (hm1 : ∀ i, 1 < m i) (hodd : ∀ i, Odd (m i)) (hinj : Function.Injective m)
    (hcov : ∀ x : ℤ, ∃ i, (m i : ℤ) ∣ (x - a i))
    (hQ : Finset.univ.lcm m ∈ candList) (hne : Finset.univ.lcm m ≠ 10395) : False := by
  classical
  set Q := Finset.univ.lcm m with hQdef
  have hdvd : ∀ i, m i ∣ Q := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  have hQne : Q ≠ 0 := by
    rw [hQdef, Finset.lcm_ne_zero_iff]
    intro i _
    have := hm1 i
    omega
  have hQpos : 0 < Q := Nat.pos_of_ne_zero hQne
  -- 滤波器：Q 的除子中 >1 且 ≠3 的
  set F : Finset ℕ := (Nat.divisors Q).filter (fun d => 1 < d ∧ d ≠ 3) with hFdef
  -- (1) 密度：∑_{d∈F} 1/d < 1
  have hF_lt : (∑ d ∈ F, (1 : ℚ) / d) < 1 := by
    have hdens : (∑ d ∈ F, Q / d) < Q := cand_density hQ hne
    have hcast : ((∑ d ∈ F, Q / d : ℕ) : ℚ) < (Q : ℚ) := by exact_mod_cast hdens
    have hEq : ((∑ d ∈ F, Q / d : ℕ) : ℚ) = (Q : ℚ) * ∑ d ∈ F, (1 : ℚ) / d := by
      rw [Finset.mul_sum]
      push_cast
      apply Finset.sum_congr rfl
      intro d hd
      have hdd : d ∣ Q := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hd0 : (d : ℚ) ≠ 0 := by
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdd hQpos
        exact_mod_cast hdpos.ne'
      have hq : (Q : ℚ) = (d : ℚ) * ((Q / d : ℕ) : ℚ) := by
        have h := Nat.div_mul_cancel hdd
        have h' : d * (Q / d) = Q := by rw [mul_comm]; exact h
        exact_mod_cast h'.symm
      rw [hq]
      field_simp
    have hQq : (0 : ℚ) < Q := by exact_mod_cast hQpos
    nlinarith [hcast, hEq]
  -- (2) 密度迫使存在 i0，m i0 = 3
  have h3mem : ∃ i0 : ι, m i0 = 3 := by
    by_contra hcon
    push_neg at hcon
    have hsub : Finset.univ.image m ⊆ F := by
      intro d hd
      rw [Finset.mem_image] at hd
      obtain ⟨i, -, rfl⟩ := hd
      rw [hFdef, Finset.mem_filter]
      refine ⟨Nat.mem_divisors.mpr ⟨hdvd i, ?_⟩, hm1 i, hcon i⟩
      have := hm1 i; omega
    have hle : (∑ i, (1 : ℚ) / (m i : ℚ)) ≤ ∑ d ∈ F, (1 : ℚ) / d := by
      have himg : (∑ i, (1 : ℚ) / (m i : ℚ)) =
          ∑ d ∈ Finset.univ.image m, (1 : ℚ) / (d : ℚ) := by
        rw [Finset.sum_image (s := Finset.univ) (g := m) (f := fun d : ℕ => (1 : ℚ) / (d : ℚ))
          (fun x _ y _ h => hinj h)]
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by positivity)
    have h1 := one_le_sum_recip_of_covering m a hm1 hcov
    linarith
  obtain ⟨i0, hi0⟩ := h3mem
  -- (3) 平移：b i = a i − a i0，则 b i0 = 0 且覆盖仍成立
  let b : ι → ℤ := fun i => a i - a i0
  have hcovb : ∀ x : ℤ, ∃ i, (m i : ℤ) ∣ (x - b i) := by
    intro x
    obtain ⟨i, hi⟩ := hcov (x + a i0)
    refine ⟨i, ?_⟩
    have hx : x - b i = x + a i0 - a i := by simp only [b]; ring
    rw [hx]; exact hi
  have hb0 : b i0 = 0 := by simp [b]
  -- (4) 模 3 加权必要条件，对 r = 1 和 r = 2
  let w : ℤ → ι → ℚ := fun r i =>
    if 3 ∣ m i then (if r ≡ b i [ZMOD 3] then (3 : ℚ) / (m i : ℚ) else 0)
    else (1 : ℚ) / (m i : ℚ)
  have hw1 : (1 : ℚ) ≤ ∑ i, w 1 i := by
    have h := one_le_weighted_sum_mod_three m b hm1 hodd hinj hcovb i0 hi0 1 (by rw [hb0]; norm_num)
    simpa [w] using h
  have hw2 : (1 : ℚ) ≤ ∑ i, w 2 i := by
    have h := one_le_weighted_sum_mod_three m b hm1 hodd hinj hcovb i0 hi0 2 (by rw [hb0]; norm_num)
    simpa [w] using h
  have hsum2 : (2 : ℚ) ≤ ∑ i, (w 1 i + w 2 i) := by
    rw [Finset.sum_add_distrib]; linarith
  -- (5) 逐项上界
  have hterm : ∀ i, w 1 i + w 2 i ≤
      (if 3 ∣ m i then (3 : ℚ) / (m i : ℚ) else 2 / (m i : ℚ)) := by
    intro i
    by_cases h3 : 3 ∣ m i
    · have h13 : ¬ ((1 : ℤ) ≡ b i [ZMOD 3] ∧ (2 : ℤ) ≡ b i [ZMOD 3]) := by
        rintro ⟨h1, h2⟩
        have h12 : (1 : ℤ) ≡ 2 [ZMOD 3] := h1.trans h2.symm
        norm_num [Int.ModEq] at h12
      by_cases h1 : (1 : ℤ) ≡ b i [ZMOD 3]
      · have h2 : ¬ (2 : ℤ) ≡ b i [ZMOD 3] := fun h2 => h13 ⟨h1, h2⟩
        simp [w, h3, h1, h2]
      · by_cases h2 : (2 : ℤ) ≡ b i [ZMOD 3]
        · simp [w, h3, h1, h2]
        · simp [w, h3, h1, h2]; positivity
    · simp [w, h3]
      ring_nf
      exact le_rfl
  have hstep2 : (2 : ℚ) ≤ ∑ i ∈ Finset.univ.erase i0, (w 1 i + w 2 i) := by
    have h0 : w 1 i0 + w 2 i0 = 0 := by
      have h1 : ¬ ((1 : ℤ) ≡ b i0 [ZMOD 3]) := by rw [hb0]; norm_num
      have h2 : ¬ ((2 : ℤ) ≡ b i0 [ZMOD 3]) := by rw [hb0]; norm_num
      simp [w, hi0, h1, h2]
    have hEq : ∑ i, (w 1 i + w 2 i) = ∑ i ∈ Finset.univ.erase i0, (w 1 i + w 2 i) := by
      rw [← Finset.sum_erase_add (s := Finset.univ) (f := fun i => w 1 i + w 2 i)
        (a := i0) (Finset.mem_univ i0), h0, add_zero]
    linarith
  have hstep3 : ∑ i ∈ Finset.univ.erase i0, (w 1 i + w 2 i) ≤
      ∑ i ∈ Finset.univ.erase i0, (if 3 ∣ m i then (3 : ℚ) / (m i : ℚ) else 2 / (m i : ℚ)) :=
    Finset.sum_le_sum (fun i _ => hterm i)
  have himg : ∑ i ∈ Finset.univ.erase i0,
        (if 3 ∣ m i then (3 : ℚ) / (m i : ℚ) else 2 / (m i : ℚ))
      = ∑ d ∈ (Finset.univ.erase i0).image m,
        (if 3 ∣ d then (3 : ℚ) / (d : ℚ) else 2 / (d : ℚ)) := by
    rw [Finset.sum_image (s := Finset.univ.erase i0) (g := m)
      (f := fun d : ℕ => if 3 ∣ d then (3 : ℚ) / (d : ℚ) else 2 / (d : ℚ))
      (fun x _ y _ h => hinj h)]
  have hsub2 : (Finset.univ.erase i0).image m ⊆ F := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨i, hi, rfl⟩ := hd
    rw [Finset.mem_erase] at hi
    rw [hFdef, Finset.mem_filter]
    refine ⟨Nat.mem_divisors.mpr ⟨hdvd i, ?_⟩, hm1 i, ?_⟩
    · have := hm1 i; omega
    · intro h
      exact hi.1 (hinj (by rw [h, hi0]))
  have hle4 : ∑ d ∈ (Finset.univ.erase i0).image m,
        (if 3 ∣ d then (3 : ℚ) / (d : ℚ) else 2 / (d : ℚ))
      ≤ ∑ d ∈ F, (if 3 ∣ d then (3 : ℚ) / (d : ℚ) else 2 / (d : ℚ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun d _ _ => by split_ifs <;> positivity)
  -- (6) 数值上界 W_3^*(Q) < 2
  have hw3 : ∑ d ∈ F, (if 3 ∣ d then (3 : ℚ) / (d : ℚ) else 2 / (d : ℚ)) < 2 := by
    have h := cand_w3 hQ hne
    have hcast : ((∑ d ∈ F, (if 3 ∣ d then 3 * (Q / d) else 2 * (Q / d)) : ℕ) : ℚ) < 2 * Q := by
      exact_mod_cast h
    have hEq : ((∑ d ∈ F, (if 3 ∣ d then 3 * (Q / d) else 2 * (Q / d)) : ℕ) : ℚ)
        = (Q : ℚ) * ∑ d ∈ F, (if 3 ∣ d then (3 : ℚ) / (d : ℚ) else 2 / (d : ℚ)) := by
      rw [Finset.mul_sum]
      push_cast
      apply Finset.sum_congr rfl
      intro d hd
      have hdd : d ∣ Q := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hd0 : (d : ℚ) ≠ 0 := by
        have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdd hQpos
        exact_mod_cast hdpos.ne'
      have hq : (Q : ℚ) = (d : ℚ) * ((Q / d : ℕ) : ℚ) := by
        have h' : d * (Q / d) = Q := by rw [mul_comm]; exact Nat.div_mul_cancel hdd
        exact_mod_cast h'.symm
      by_cases h3d : 3 ∣ d
      · simp only [if_pos h3d]
        rw [hq]; field_simp
      · simp only [if_neg h3d]
        rw [hq]; field_simp
    have hQq : (0 : ℚ) < Q := by exact_mod_cast hQpos
    nlinarith [hcast, hEq]
  linarith [hstep2, hstep3, himg, hle4, hw3]

#print axioms no_cover_of_candidate

end Erdos7
