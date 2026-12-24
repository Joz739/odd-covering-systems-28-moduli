import Mathlib

open Finset

namespace Erdos7

section GeometricSimpson

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- A hyperplane (subcube) of a finite product: fix the coordinates in `F` to `v`. -/
structure Subcube (ι : Type) (S : ι → Type) where
  F : Finset ι
  v : (i : ι) → i ∈ F → S i

noncomputable instance Subcube.decEq (ι : Type) (S : ι → Type) : DecidableEq (Subcube ι S) :=
  Classical.decEq _

/-- The set of points of the subcube. -/
def Subcube.points (H : Subcube ι S) : Finset ((i : ι) → S i) :=
  Finset.univ.filter (fun x => ∀ i (hi : i ∈ H.F), x i = H.v i hi)

/-- A family of subcubes covers the full product. -/
def IsCover (A : Finset (Subcube ι S)) : Prop :=
  ∀ x : (i : ι) → S i, ∃ H ∈ A, x ∈ H.points

/-- A cover is minimal if no member can be removed. -/
def IsMinimalCover (A : Finset (Subcube ι S)) : Prop :=
  IsCover A ∧ ∀ H ∈ A, ¬ IsCover (A.erase H)

/-- The set of coordinates fixed by at least one member of the family. -/
def fixedCoords (A : Finset (Subcube ι S)) : Finset ι :=
  A.biUnion fun H => H.F

lemma mem_points_iff (H : Subcube ι S) (x : (i : ι) → S i) :
    x ∈ H.points ↔ ∀ i (hi : i ∈ H.F), x i = H.v i hi := by
  simp [Subcube.points]

/-- In a minimal cover every member has a "private" point. -/
lemma exists_private_point (A : Finset (Subcube ι S)) (hA : IsMinimalCover A)
    {H : Subcube ι S} (hH : H ∈ A) :
    ∃ x : (i : ι) → S i, x ∈ H.points ∧ ∀ H' ∈ A, H' ≠ H → x ∉ H'.points := by
  have hnot : ¬ IsCover (A.erase H) := hA.2 H hH
  simp only [IsCover, not_forall, not_exists] at hnot
  obtain ⟨x, hx⟩ := hnot
  obtain ⟨H', hH', hxH'⟩ := hA.1 x
  have hH'eq : H' = H := by
    by_contra hne
    exact hx H' ⟨Finset.mem_erase.mpr ⟨hne, hH'⟩, hxH'⟩
  subst hH'eq
  refine ⟨x, hxH', ?_⟩
  intro H'' hH'' hne hx''
  exact hx H'' ⟨Finset.mem_erase.mpr ⟨hne, hH''⟩, hx''⟩

/-! ### Covers of an arbitrary subcube (box) -/

/-- `A` covers the subcube `D`. -/
def Covers (D : Subcube ι S) (A : Finset (Subcube ι S)) : Prop :=
  ∀ x ∈ D.points, ∃ H ∈ A, x ∈ H.points

/-- `A` is a minimal cover of the subcube `D`. -/
def IsMinimalCoverOn (D : Subcube ι S) (A : Finset (Subcube ι S)) : Prop :=
  Covers D A ∧ ∀ H ∈ A, ¬ Covers D (A.erase H)

/-- Coordinates fixed by `A` relative to the box `D`. -/
def fixedCoordsOn (D : Subcube ι S) (A : Finset (Subcube ι S)) : Finset ι :=
  A.biUnion fun H => H.F \ D.F

lemma mem_fixedCoordsOn_iff {D : Subcube ι S} {A : Finset (Subcube ι S)} {j : ι} :
    j ∈ fixedCoordsOn D A ↔ ∃ H ∈ A, j ∈ H.F ∧ j ∉ D.F := by
  rw [fixedCoordsOn, Finset.mem_biUnion]
  constructor
  · rintro ⟨H, hH, hj⟩
    rw [Finset.mem_sdiff] at hj
    exact ⟨H, hH, hj.1, hj.2⟩
  · rintro ⟨H, hH, hjF, hjD⟩
    exact ⟨H, hH, Finset.mem_sdiff.mpr ⟨hjF, hjD⟩⟩

/-- A minimal cover of a box has a private point for every member. -/
lemma exists_private_point_on (D : Subcube ι S) (A : Finset (Subcube ι S))
    (hA : IsMinimalCoverOn D A) {H : Subcube ι S} (hH : H ∈ A) :
    ∃ x, x ∈ D.points ∧ x ∈ H.points ∧
      ∀ H' ∈ A, H' ≠ H → x ∉ H'.points := by
  have hnot : ¬ Covers D (A.erase H) := hA.2 H hH
  rw [Covers, not_forall] at hnot
  obtain ⟨x, hx⟩ := hnot
  rw [_root_.not_imp] at hx
  obtain ⟨hxD, hxno⟩ := hx
  have hxno' : ∀ H' ∈ A.erase H, x ∉ H'.points := by
    intro H' hH' hx'
    exact hxno ⟨H', hH', hx'⟩
  obtain ⟨H', hH', hxH'⟩ := hA.1 x hxD
  have hH'eq : H' = H := by
    by_contra hne
    exact hxno' H' (Finset.mem_erase.mpr ⟨hne, hH'⟩) hxH'
  subst hH'eq
  refine ⟨x, hxD, hxH', ?_⟩
  intro H'' hH'' hne hx''
  exact hxno' H'' (Finset.mem_erase.mpr ⟨hne, hH''⟩) hx''

/-- Any cover of a box contains a minimal subcover. -/
lemma exists_minimal_subcover (D : Subcube ι S) :
    ∀ (A : Finset (Subcube ι S)), Covers D A →
      ∃ B ⊆ A, IsMinimalCoverOn D B := by
  intro A
  let P : ℕ → Prop := fun n => ∀ A : Finset (Subcube ι S), A.card = n → Covers D A →
      ∃ B ⊆ A, IsMinimalCoverOn D B
  have hP : ∀ n, P n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hcard hcov
      by_cases hmin : ∀ H ∈ A, ¬ Covers D (A.erase H)
      · exact ⟨A, Finset.Subset.refl A, hcov, hmin⟩
      · push_neg at hmin
        obtain ⟨H, hH, hcov'⟩ := hmin
        have hlt : (A.erase H).card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hH
        obtain ⟨B, hBA, hBmin⟩ := ih (A.erase H).card hlt (A.erase H) rfl hcov'
        exact ⟨B, hBA.trans (Finset.erase_subset H A), hBmin⟩
  exact hP A.card A rfl

/-- Updating one coordinate of a point in the product. -/
noncomputable def updatePt (x : (i : ι) → S i) (i : ι) (s : S i) :
    (j : ι) → S j :=
  fun j => if h : j = i then h.symm ▸ s else x j

@[simp] lemma updatePt_self (x : (i : ι) → S i) (i : ι) (s : S i) :
    updatePt x i s i = s := by
  simp [updatePt]

lemma updatePt_ne (x : (i : ι) → S i) {i j : ι} (s : S i) (hji : j ≠ i) :
    updatePt x i s j = x j := by
  simp [updatePt, hji]

lemma mem_points_updatePt_of_not_mem (H : Subcube ι S) (x : (i : ι) → S i)
    {i : ι} (hi : i ∉ H.F) (s : S i) :
    updatePt x i s ∈ H.points ↔ x ∈ H.points := by
  rw [mem_points_iff, mem_points_iff]
  constructor
  · intro h j hj
    have hne : j ≠ i := fun hji => hi (hji ▸ hj)
    have hval := h j hj
    rwa [updatePt_ne x s hne] at hval
  · intro h j hj
    have hne : j ≠ i := fun hji => hi (hji ▸ hj)
    rw [updatePt_ne x s hne]
    exact h j hj

/-- Fixing one additional coordinate of a box. -/
noncomputable def Subcube.fix (D : Subcube ι S) (i : ι) (hi : i ∉ D.F) (s : S i) :
    Subcube ι S where
  F := insert i D.F
  v j hj :=
    if h : j = i then h.symm ▸ s
    else D.v j (by
      rcases Finset.mem_insert.mp hj with hji | hjD
      · exact absurd hji h
      · exact hjD)

lemma mem_points_fix_iff (D : Subcube ι S) {i : ι} (hi : i ∉ D.F) (s : S i)
    (x : (j : ι) → S j) :
    x ∈ (D.fix i hi s).points ↔ x ∈ D.points ∧ x i = s := by
  rw [mem_points_iff, mem_points_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j hj
      have hj' : j ∈ insert i D.F := Finset.mem_insert_of_mem hj
      have hval := h j hj'
      have hji : j ≠ i := fun hji => hi (hji ▸ hj)
      simpa [Subcube.fix, hji] using hval
    · have hi' : i ∈ insert i D.F := Finset.mem_insert_self i D.F
      have hval := h i hi'
      simpa [Subcube.fix] using hval
  · rintro ⟨hD, hxi⟩ j hj
    change j ∈ insert i D.F at hj
    rw [Finset.mem_insert] at hj
    rcases hj with rfl | hjD
    · simp [Subcube.fix, hxi]
    · have hji : j ≠ i := fun hji => hi (hji ▸ hjD)
      simpa [Subcube.fix, hji] using hD j hjD

lemma nonempty_of_mem_fixedCoordsOn (D : Subcube ι S) (A : Finset (Subcube ι S))
    (hA : IsMinimalCoverOn D A) {i : ι} (hi : i ∈ fixedCoordsOn D A) :
    Nonempty (S i) := by
  by_contra h
  rw [not_nonempty_iff] at h
  haveI : IsEmpty (S i) := h
  have hempty : D.points = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact isEmptyElim (x i)
  obtain ⟨H, hH, hiHF, hiHD⟩ := (mem_fixedCoordsOn_iff).mp hi
  have hcovErase : Covers D (A.erase H) := by
    intro x hx
    rw [hempty] at hx
    simp at hx
  exact hA.2 H hH hcovErase

/-- If `i` is fixed somewhere relative to `D`, then every slice `x i = s` needs a
member of `A` which fixes `i` to `s`. -/
lemma exists_mem_fix_of_mem_fixedCoordsOn (D : Subcube ι S) (A : Finset (Subcube ι S))
    (hA : IsMinimalCoverOn D A) {i : ι} (hi : i ∈ fixedCoordsOn D A) (s : S i) :
    ∃ (H : Subcube ι S) (hH : H ∈ A) (hiH : i ∈ H.F), H.v i hiH = s := by
  obtain ⟨H0, hH0A, hiH0F, hiH0D⟩ := (mem_fixedCoordsOn_iff).mp hi
  by_contra hno
  have hno' : ∀ H ∈ A, ∀ (hiH : i ∈ H.F), H.v i hiH ≠ s := by
    intro H hH hiH heq
    exact hno ⟨H, hH, hiH, heq⟩
  let Ai : Finset (Subcube ι S) := A.filter (fun H => i ∉ H.F)
  have hcov_slice : Covers (D.fix i hiH0D s) Ai := by
    intro x hx
    have hxD : x ∈ D.points := ((mem_points_fix_iff D hiH0D s x).mp hx).1
    obtain ⟨H, hHA, hxH⟩ := hA.1 x hxD
    have hiH : i ∉ H.F := by
      by_contra hiHF
      have hxi : x i = s := ((mem_points_fix_iff D hiH0D s x).mp hx).2
      have hxHi : x i = H.v i hiHF := (mem_points_iff H x).mp hxH i hiHF
      exact hno' H hHA hiHF (hxHi.symm.trans hxi)
    exact ⟨H, Finset.mem_filter.mpr ⟨hHA, hiH⟩, hxH⟩
  have hcov_D : Covers D Ai := by
    intro x hxD
    let y := updatePt x i s
    have hyD : y ∈ D.points := (mem_points_updatePt_of_not_mem D x hiH0D s).mpr hxD
    have hyi : y i = s := updatePt_self x i s
    have hySlice : y ∈ (D.fix i hiH0D s).points :=
      (mem_points_fix_iff D hiH0D s y).mpr ⟨hyD, hyi⟩
    obtain ⟨H, hHAi, hyH⟩ := hcov_slice y hySlice
    have hHA : H ∈ A := (Finset.mem_filter.mp hHAi).1
    have hiH : i ∉ H.F := (Finset.mem_filter.mp hHAi).2
    have hxH : x ∈ H.points := (mem_points_updatePt_of_not_mem H x hiH s).mp hyH
    exact ⟨H, hHAi, hxH⟩
  have hH0not : H0 ∉ Ai := by
    simp [Ai, hiH0F]
  have hsub : Ai ⊆ A.erase H0 := by
    intro H hH
    rw [Finset.mem_erase]
    refine ⟨?_, (Finset.mem_filter.mp hH).1⟩
    intro hEq
    exact hH0not (hEq ▸ hH)
  apply hA.2 H0 hH0A
  intro x hx
  obtain ⟨H, hHAi, hxH⟩ := hcov_D x hx
  exact ⟨H, hsub hHAi, hxH⟩

/-- A hyperplane fixing `i` to `s` cannot belong to a minimal cover of the slice `x i = s'`
when `s ≠ s'`. -/
lemma not_mem_minimal_slice_of_fix_ne (D : Subcube ι S) {i : ι} (hi : i ∉ D.F)
    {s s' : S i} (hne : s ≠ s')
    {B : Finset (Subcube ι S)} (hB : IsMinimalCoverOn (D.fix i hi s') B)
    {H : Subcube ι S} (hHF : i ∈ H.F) (hval : H.v i hHF = s) : H ∉ B := by
  intro hHB
  obtain ⟨x, hxD, hxH, _⟩ := exists_private_point_on (D.fix i hi s') B hB hHB
  have hxi' : x i = s' := ((mem_points_fix_iff D hi s' x).mp hxD).2
  have hxi : x i = s := ((mem_points_iff H x).mp hxH i hHF).trans hval
  exact hne (hxi.symm.trans hxi')

lemma sum_range_sdiff_chain {α : Type*} [DecidableEq α] (R : ℕ → Finset α) (w : α → ℕ)
    (p : ℕ) (hmono : ∀ t < p, R t ⊆ R (t + 1)) :
    ∑ t ∈ Finset.range p, (∑ j ∈ R (t + 1) \ R t, w j) =
      ∑ j ∈ R p \ R 0, w j := by
  induction p with
  | zero => simp
  | succ n ih =>
    have hmono' : ∀ t < n, R t ⊆ R (t + 1) :=
      fun t ht => hmono t (Nat.lt_succ_of_lt ht)
    rw [Finset.sum_range_succ, ih hmono']
    have hdisj : Disjoint (R n \ R 0) (R (n + 1) \ R n) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_sdiff] at hx hx'
      exact hx'.2 hx.1
    have hunion : (R n \ R 0) ∪ (R (n + 1) \ R n) = R (n + 1) \ R 0 := by
      have h0n : R 0 ⊆ R n := by
        have aux : ∀ m, m ≤ n → R 0 ⊆ R m := by
          intro m hm
          induction m with
          | zero => exact Finset.Subset.refl _
          | succ k ihk =>
            exact (ihk (Nat.le_of_succ_le hm)).trans (hmono k (by omega))
        exact aux n (Nat.le_refl n)
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (⟨hxn, hx0⟩ | ⟨hxn1, hxn⟩)
        · exact ⟨hmono n (Nat.lt_succ_self n) hxn, hx0⟩
        · exact ⟨hxn1, fun hx0 => hxn (h0n hx0)⟩
      · rintro ⟨hxn1, hx0⟩
        by_cases hxn : x ∈ R n
        · exact Or.inl ⟨hxn, hx0⟩
        · exact Or.inr ⟨hxn1, hxn⟩
    rw [← Finset.sum_union hdisj, hunion]

noncomputable def topCube : Subcube ι S where
  F := ∅
  v i hi := False.elim ((Finset.notMem_empty i) hi)

lemma topCube_points : (topCube : Subcube ι S).points = Finset.univ := by
  ext x
  rw [mem_points_iff]
  simp [topCube]

lemma covers_topCube_iff (A : Finset (Subcube ι S)) :
    Covers topCube A ↔ IsCover A := by
  simp [Covers, IsCover, topCube_points]

lemma isMinimalCoverOn_topCube_iff (A : Finset (Subcube ι S)) :
    IsMinimalCoverOn topCube A ↔ IsMinimalCover A := by
  simp [IsMinimalCoverOn, IsMinimalCover, covers_topCube_iff]

lemma fixedCoordsOn_topCube (A : Finset (Subcube ι S)) :
    fixedCoordsOn topCube A = fixedCoords A := by
  simp [fixedCoordsOn, fixedCoords, topCube]

theorem simpson_box_aux (m : ℕ) :
    ∀ (D : Subcube ι S) (A : Finset (Subcube ι S)),
      (fixedCoordsOn D A).card = m →
      IsMinimalCoverOn D A →
      ∀ I : Finset ι, I ⊂ fixedCoordsOn D A →
        ∑ j ∈ fixedCoordsOn D A \ I, (Fintype.card (S j) - 1) + 1
          ≤ (A.filter (fun H => ¬ (H.F \ D.F) ⊆ I)).card := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro D A hcard hA I hI
    let F : Finset ι := fixedCoordsOn D A
    have hI_sub : I ⊆ F := hI.subset
    have hI_ne : I ≠ F := hI.ne
    have hdiff : ∃ i ∈ F, i ∉ I := by
      by_contra h
      push_neg at h
      exact hI_ne (Finset.Subset.antisymm hI_sub h)
    obtain ⟨i, hiF, hiI⟩ := hdiff
    obtain ⟨Hfix, hHfixA, hiHfixF, hiD⟩ := (mem_fixedCoordsOn_iff).mp hiF
    have hSnontriv : Nonempty (S i) := nonempty_of_mem_fixedCoordsOn D A hA hiF
    haveI : Nonempty (S i) := hSnontriv
    let p : ℕ := Fintype.card (S i)
    have hp_pos : 0 < p := Fintype.card_pos
    let e : S i ≃ Fin p := Fintype.equivFin (S i)

    have hBexists : ∀ s : S i, ∃ B ⊆ A, IsMinimalCoverOn (D.fix i hiD s) B := by
      intro s
      apply exists_minimal_subcover
      intro x hx
      have hxD : x ∈ D.points := ((mem_points_fix_iff D hiD s x).mp hx).1
      exact hA.1 x hxD
    let B : S i → Finset (Subcube ι S) := fun s => Classical.choose (hBexists s)
    have hBspec : ∀ s, B s ⊆ A ∧ IsMinimalCoverOn (D.fix i hiD s) (B s) :=
      fun s => Classical.choose_spec (hBexists s)
    have hB_sub : ∀ s, B s ⊆ A := fun s => (hBspec s).1
    have hB_min : ∀ s, IsMinimalCoverOn (D.fix i hiD s) (B s) := fun s => (hBspec s).2

    let Tn : ℕ → Finset ι := fun t =>
      if ht : t < p then
        fixedCoordsOn (D.fix i hiD (e.symm ⟨t, ht⟩)) (B (e.symm ⟨t, ht⟩))
      else ∅
    let R : ℕ → Finset ι := fun t => I ∪ (Finset.range t).biUnion Tn
    let In : ℕ → Finset ι := fun t => R t ∩ Tn t
    let J : Finset ℕ := (Finset.range p).filter (fun t => In t ⊂ Tn t)

    have hR_zero : R 0 = I := by simp [R]
    have hR_succ : ∀ t, R (t + 1) = R t ∪ Tn t := by
      intro t
      ext x
      simp only [R, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
        Finset.range_add_one, Finset.mem_insert]
      constructor
      · rintro (hxI | ⟨u, hu, hux⟩)
        · exact Or.inl (Or.inl hxI)
        · rcases hu with rfl | hu
          · exact Or.inr hux
          · exact Or.inl (Or.inr ⟨u, hu, hux⟩)
      · rintro ((hxI | ⟨u, hu, hux⟩) | hxT)
        · exact Or.inl hxI
        · exact Or.inr ⟨u, Or.inr hu, hux⟩
        · exact Or.inr ⟨t, Or.inl rfl, hxT⟩
    have hR_mono : ∀ {a b : ℕ}, a ≤ b → R a ⊆ R b := by
      intro a b hab x hx
      simp only [R, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range] at hx ⊢
      rcases hx with hxI | ⟨u, hu, hux⟩
      · exact Or.inl hxI
      · exact Or.inr ⟨u, lt_of_lt_of_le hu hab, hux⟩
    have hI_sub_R : ∀ t, I ⊆ R t := by
      intro t j hj
      simp only [R, Finset.mem_union]
      exact Or.inl hj

    have hT_sub_F : ∀ s : S i,
        fixedCoordsOn (D.fix i hiD s) (B s) ⊆ F.erase i := by
      intro s j hj
      rw [mem_fixedCoordsOn_iff] at hj
      obtain ⟨H, hHB, hjHF, hjnot⟩ := hj
      have hHA : H ∈ A := hB_sub s hHB
      have hjF : j ∈ F := by
        rw [mem_fixedCoordsOn_iff]
        refine ⟨H, hHA, hjHF, ?_⟩
        intro hjDF
        apply hjnot
        change j ∈ insert i D.F
        exact Finset.mem_insert_of_mem hjDF
      have hji : j ≠ i := by
        intro hji
        apply hjnot
        change j ∈ insert i D.F
        rw [hji]
        exact Finset.mem_insert_self i D.F
      rw [Finset.mem_erase]
      exact ⟨hji, hjF⟩
    have hTn_sub_F : ∀ t, Tn t ⊆ F.erase i := by
      intro t
      by_cases ht : t < p
      · have hTn : Tn t =
            fixedCoordsOn (D.fix i hiD (e.symm ⟨t, ht⟩)) (B (e.symm ⟨t, ht⟩)) := by
          simp [Tn, ht]
        rw [hTn]
        exact hT_sub_F _
      · have hTn : Tn t = ∅ := by simp [Tn, ht]
        rw [hTn]
        exact Finset.empty_subset _
    have hTn_sub_F' : ∀ t, Tn t ⊆ F := fun t => (hTn_sub_F t).trans (Finset.erase_subset i F)
    have hR_sub_F : ∀ t, R t ⊆ F := by
      intro t j hj
      simp only [R, Finset.mem_union, Finset.mem_biUnion] at hj
      rcases hj with hjI | ⟨u, hu, hju⟩
      · exact hI_sub hjI
      · exact hTn_sub_F' u hju

    have hUnionT : F.erase i ⊆
        Finset.univ.biUnion (fun s : S i => fixedCoordsOn (D.fix i hiD s) (B s)) := by
      intro j hj
      rw [Finset.mem_erase] at hj
      obtain ⟨hji, hjF⟩ := hj
      rw [mem_fixedCoordsOn_iff] at hjF
      obtain ⟨H, hHA, hjHF, hjD⟩ := hjF
      obtain ⟨x, hxD, hxH, hxpriv⟩ := exists_private_point_on D A hA hHA
      let s : S i := x i
      have hxSlice : x ∈ (D.fix i hiD s).points :=
        (mem_points_fix_iff D hiD s x).mpr ⟨hxD, rfl⟩
      obtain ⟨H', hH'B, hxH'⟩ := (hB_min s).1 x hxSlice
      have hH'A : H' ∈ A := hB_sub s hH'B
      have hH'eq : H' = H := by
        by_contra hne
        exact hxpriv H' hH'A hne hxH'
      have hHB : H ∈ B s := by rwa [hH'eq] at hH'B
      rw [Finset.mem_biUnion]
      refine ⟨s, Finset.mem_univ s, ?_⟩
      rw [mem_fixedCoordsOn_iff]
      refine ⟨H, hHB, hjHF, ?_⟩
      intro hjSlice
      change j ∈ insert i D.F at hjSlice
      rw [Finset.mem_insert] at hjSlice
      rcases hjSlice with hji' | hjDF
      · exact hji hji'
      · exact hjD hjDF
    have hR_p : R p = F.erase i := by
      have hTn_union : (Finset.range p).biUnion Tn = F.erase i := by
        ext j
        rw [Finset.mem_biUnion]
        constructor
        · rintro ⟨t, ht, hjt⟩
          have ht' : t < p := Finset.mem_range.mp ht
          have hTn : Tn t =
              fixedCoordsOn (D.fix i hiD (e.symm ⟨t, ht'⟩)) (B (e.symm ⟨t, ht'⟩)) := by
            simp [Tn, ht']
          rw [hTn] at hjt
          exact hT_sub_F _ hjt
        · intro hj
          have hjU := hUnionT hj
          rw [Finset.mem_biUnion] at hjU
          obtain ⟨s, _, hjs⟩ := hjU
          have hlt : (e s).val < p := (e s).isLt
          refine ⟨(e s).val, Finset.mem_range.mpr hlt, ?_⟩
          have hTn : Tn (e s).val =
              fixedCoordsOn (D.fix i hiD (e.symm ⟨(e s).val, hlt⟩))
                (B (e.symm ⟨(e s).val, hlt⟩)) := by
            simp [Tn, hlt]
          rw [hTn]
          have heq : e.symm ⟨(e s).val, hlt⟩ = s := by simp
          rwa [heq]
      ext j
      simp only [R, Finset.mem_union]
      rw [hTn_union]
      rw [Finset.mem_erase]
      constructor
      · rintro (hjI | ⟨hji, hjF⟩)
        · exact ⟨fun hji => hiI (hji ▸ hjI), hI_sub hjI⟩
        · exact ⟨hji, hjF⟩
      · rintro ⟨hji, hjF⟩
        exact Or.inr ⟨hji, hjF⟩

    have hIn_sub_T : ∀ t, In t ⊆ Tn t := fun t => Finset.inter_subset_right
    have hIn_sub_R : ∀ t, In t ⊆ R t := fun t => Finset.inter_subset_left
    have hIn_eq_of_not_J : ∀ t, t < p → t ∉ J → In t = Tn t := by
      intro t ht htJ
      have hnot : ¬ In t ⊂ Tn t := by
        intro hss
        exact htJ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hss⟩)
      by_contra hne
      exact hnot (Finset.ssubset_iff_subset_ne.mpr ⟨hIn_sub_T t, hne⟩)
    have hR_succ_eq_of_not_J : ∀ t, t < p → t ∉ J → R (t + 1) = R t := by
      intro t ht htJ
      have hEq : In t = Tn t := hIn_eq_of_not_J t ht htJ
      have hTnSubR : Tn t ⊆ R t := by
        intro j hj
        have hjIn : j ∈ In t := by rw [hEq]; exact hj
        exact hIn_sub_R t hjIn
      rw [hR_succ]
      ext j
      simp only [Finset.mem_union]
      constructor
      · rintro (hj | hj)
        · exact hj
        · exact hTnSubR hj
      · intro hj
        exact Or.inl hj

    let Qn : ℕ → Finset (Subcube ι S) := fun t =>
      if ht : t < p then
        (B (e.symm ⟨t, ht⟩)).filter
          (fun H => ¬ (H.F \ (D.fix i hiD (e.symm ⟨t, ht⟩)).F) ⊆ In t)
      else ∅
    have hQn_eq : ∀ t (ht : t < p),
        Qn t = (B (e.symm ⟨t, ht⟩)).filter
          (fun H => ¬ (H.F \ (D.fix i hiD (e.symm ⟨t, ht⟩)).F) ⊆ In t) := by
      intro t ht
      simp [Qn, ht]
    have hQn_sub_B : ∀ t (ht : t < p), Qn t ⊆ B (e.symm ⟨t, ht⟩) := by
      intro t ht H hH
      rw [hQn_eq t ht] at hH
      exact (Finset.mem_filter.mp hH).1

    have hQn_lower : ∀ t ∈ J,
        (∑ j ∈ Tn t \ In t, (Fintype.card (S j) - 1)) + 1 ≤ (Qn t).card := by
      intro t htJ
      have htRange : t ∈ Finset.range p := (Finset.mem_filter.mp htJ).1
      have ht : t < p := Finset.mem_range.mp htRange
      have hproper : In t ⊂ Tn t := (Finset.mem_filter.mp htJ).2
      let s := e.symm ⟨t, ht⟩
      have hTn_eq : Tn t = fixedCoordsOn (D.fix i hiD s) (B s) := by simp [Tn, ht, s]
      have hproper' : In t ⊂ fixedCoordsOn (D.fix i hiD s) (B s) := by rwa [hTn_eq] at hproper
      have hcardlt : (fixedCoordsOn (D.fix i hiD s) (B s)).card < m := by
        rw [← hcard]
        calc (fixedCoordsOn (D.fix i hiD s) (B s)).card
            ≤ (F.erase i).card := Finset.card_le_card (hT_sub_F s)
          _ < F.card := Finset.card_erase_lt_of_mem hiF
      have hIH := ih (fixedCoordsOn (D.fix i hiD s) (B s)).card hcardlt
          (D.fix i hiD s) (B s) rfl (hB_min s) (In t) hproper'
      have hIH' : (∑ j ∈ Tn t \ In t, (Fintype.card (S j) - 1)) + 1 ≤
          ((B s).filter (fun H => ¬ (H.F \ (D.fix i hiD s).F) ⊆ In t)).card := by
        rw [hTn_eq]
        exact hIH
      have hQeq : Qn t =
          (B s).filter (fun H => ¬ (H.F \ (D.fix i hiD s).F) ⊆ In t) := by
        rw [hQn_eq t ht]
      rw [hQeq]
      exact hIH'

    have hQ_rel_sub_T : ∀ t (ht : t < p) {H}, H ∈ Qn t →
        H.F \ (D.fix i hiD (e.symm ⟨t, ht⟩)).F ⊆ Tn t := by
      intro t ht H hHQ j hj
      rw [hQn_eq t ht] at hHQ
      have hHB : H ∈ B (e.symm ⟨t, ht⟩) := (Finset.mem_filter.mp hHQ).1
      rw [Finset.mem_sdiff] at hj
      have hTn : Tn t =
          fixedCoordsOn (D.fix i hiD (e.symm ⟨t, ht⟩)) (B (e.symm ⟨t, ht⟩)) := by
        simp [Tn, ht]
      rw [hTn, mem_fixedCoordsOn_iff]
      exact ⟨H, hHB, hj.1, hj.2⟩
    have hQ_rel_not_R : ∀ t (ht : t < p) {H}, H ∈ Qn t →
        ¬ (H.F \ insert i D.F ⊆ R t) := by
      intro t ht H hHQ hsubR
      have hHQ' := hHQ
      rw [hQn_eq t ht] at hHQ
      have hHnot : ¬ (H.F \ (D.fix i hiD (e.symm ⟨t, ht⟩)).F ⊆ In t) :=
        (Finset.mem_filter.mp hHQ).2
      apply hHnot
      intro j hj
      have hj' : j ∈ H.F \ insert i D.F := hj
      change j ∈ R t ∩ Tn t
      rw [Finset.mem_inter]
      refine ⟨hsubR hj', ?_⟩
      exact hQ_rel_sub_T t ht (H := H) hHQ' hj

    have hQn_disjoint : ∀ t u, t < p → u < p → t ≠ u → Disjoint (Qn t) (Qn u) := by
      intro t u ht hu hne
      rw [Finset.disjoint_left]
      intro H hHt hHu
      have hsubTt := hQ_rel_sub_T t ht (H := H) hHt
      have hsubTu := hQ_rel_sub_T u hu (H := H) hHu
      have hnotRt := hQ_rel_not_R t ht (H := H) hHt
      have hnotRu := hQ_rel_not_R u hu (H := H) hHu
      have hsubRt1 : H.F \ insert i D.F ⊆ R (t + 1) := by
        intro j hj
        have hj' : j ∈ H.F \ (D.fix i hiD (e.symm ⟨t, ht⟩)).F := hj
        have hjT : j ∈ Tn t := hsubTt hj'
        rw [hR_succ, Finset.mem_union]
        exact Or.inr hjT
      have hsubRu1 : H.F \ insert i D.F ⊆ R (u + 1) := by
        intro j hj
        have hj' : j ∈ H.F \ (D.fix i hiD (e.symm ⟨u, hu⟩)).F := hj
        have hjT : j ∈ Tn u := hsubTu hj'
        rw [hR_succ, Finset.mem_union]
        exact Or.inr hjT
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : t + 1 ≤ u := Nat.succ_le_of_lt hlt
        exact hnotRu (fun j hj => hR_mono hle (hsubRt1 hj))
      · have hle : u + 1 ≤ t := Nat.succ_le_of_lt hgt
        exact hnotRt (fun j hj => hR_mono hle (hsubRu1 hj))

    have hJ_sub_range : J ⊆ Finset.range p := Finset.filter_subset _ _
    have hRel_diff : ∀ t, t < p → Tn t \ In t = R (t + 1) \ R t := by
      intro t ht
      ext j
      rw [hR_succ]
      change j ∈ Tn t \ (R t ∩ Tn t) ↔ j ∈ (R t ∪ Tn t) \ R t
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hjT, hjnot⟩
        refine ⟨Or.inr hjT, ?_⟩
        intro hjR
        exact hjnot ⟨hjR, hjT⟩
      · rintro ⟨hjRT, hjnotR⟩
        have hjT : j ∈ Tn t := by
          rcases hjRT with hjR | hjT
          · exact absurd hjR hjnotR
          · exact hjT
        refine ⟨hjT, ?_⟩
        intro hjIn
        exact hjnotR hjIn.1
    have hTele_eq : ∑ t ∈ J, (∑ j ∈ Tn t \ In t, (Fintype.card (S j) - 1)) =
        ∑ j ∈ (F.erase i) \ I, (Fintype.card (S j) - 1) := by
      have hSumRange_eq : ∑ t ∈ Finset.range p, (∑ j ∈ Tn t \ In t, (Fintype.card (S j) - 1)) =
          ∑ t ∈ J, (∑ j ∈ Tn t \ In t, (Fintype.card (S j) - 1)) := by
        symm
        apply Finset.sum_subset hJ_sub_range
        intro t htRange htnotJ
        have ht : t < p := Finset.mem_range.mp htRange
        have hRsuccEq := hR_succ_eq_of_not_J t ht htnotJ
        have hdiff : Tn t \ In t = ∅ := by
          rw [hRel_diff t ht, hRsuccEq, Finset.sdiff_self]
        simp [hdiff]
      calc ∑ t ∈ J, (∑ j ∈ Tn t \ In t, (Fintype.card (S j) - 1))
          = ∑ t ∈ Finset.range p, (∑ j ∈ Tn t \ In t, (Fintype.card (S j) - 1)) :=
            hSumRange_eq.symm
        _ = ∑ t ∈ Finset.range p, (∑ j ∈ R (t + 1) \ R t, (Fintype.card (S j) - 1)) := by
          apply Finset.sum_congr rfl
          intro t htRange
          rw [hRel_diff t (Finset.mem_range.mp htRange)]
        _ = ∑ j ∈ R p \ R 0, (Fintype.card (S j) - 1) := by
          apply sum_range_sdiff_chain R (fun j => Fintype.card (S j) - 1) p
          intro t ht
          rw [hR_succ]
          exact Finset.subset_union_left
        _ = ∑ j ∈ (F.erase i) \ I, (Fintype.card (S j) - 1) := by
          rw [hR_p, hR_zero]
    have hQsum_ge : (∑ j ∈ (F.erase i) \ I, (Fintype.card (S j) - 1)) + J.card ≤
        ∑ t ∈ J, (Qn t).card := by
      have h1 := Finset.sum_le_sum (fun t htJ => hQn_lower t htJ)
      have hL : ∑ t ∈ J, ((∑ j ∈ Tn t \ In t, (Fintype.card (S j) - 1)) + 1) =
          (∑ t ∈ J, (∑ j ∈ Tn t \ In t, (Fintype.card (S j) - 1))) + J.card := by
        rw [Finset.sum_add_distrib]
        simp
      rw [hL, hTele_eq] at h1
      exact h1

    have hHExists : ∀ s : S i,
        ∃ (H : Subcube ι S) (hH : H ∈ A) (hiH : i ∈ H.F), H.v i hiH = s :=
      fun s => exists_mem_fix_of_mem_fixedCoordsOn D A hA hiF s
    let Ht : ℕ → Subcube ι S := fun t =>
      if ht : t < p then Classical.choose (hHExists (e.symm ⟨t, ht⟩)) else topCube
    have hHt_spec : ∀ t (ht : t < p),
        ∃ (hH : Ht t ∈ A) (hiH : i ∈ (Ht t).F),
          (Ht t).v i hiH = e.symm ⟨t, ht⟩ := by
      intro t ht
      have hEq : Ht t = Classical.choose (hHExists (e.symm ⟨t, ht⟩)) := by
        simp [Ht, ht]
      rw [hEq]
      exact Classical.choose_spec (hHExists (e.symm ⟨t, ht⟩))
    let Extra : Finset (Subcube ι S) := (Finset.range p \ J).image Ht
    have hExtra_sub_Good : Extra ⊆ A.filter (fun H => ¬ (H.F \ D.F) ⊆ I) := by
      intro H hH
      rw [Finset.mem_image] at hH
      obtain ⟨t, htmem, rfl⟩ := hH
      rw [Finset.mem_sdiff, Finset.mem_range] at htmem
      obtain ⟨ht, htJ⟩ := htmem
      obtain ⟨hHtA, hiHtF, hHtval⟩ := hHt_spec t ht
      refine Finset.mem_filter.mpr ⟨hHtA, ?_⟩
      intro hsub
      have hi_rel : i ∈ (Ht t).F \ D.F := Finset.mem_sdiff.mpr ⟨hiHtF, hiD⟩
      exact hiI (hsub hi_rel)
    have hExtra_disj_Q : Disjoint Extra (J.biUnion Qn) := by
      rw [Finset.disjoint_left]
      intro H hHE hHQ
      rw [Finset.mem_image] at hHE
      obtain ⟨t, htmem, rfl⟩ := hHE
      rw [Finset.mem_sdiff, Finset.mem_range] at htmem
      obtain ⟨ht, htJ⟩ := htmem
      rw [Finset.mem_biUnion] at hHQ
      obtain ⟨u, huJ, hHu⟩ := hHQ
      have huRange : u ∈ Finset.range p := (Finset.mem_filter.mp huJ).1
      have hu : u < p := Finset.mem_range.mp huRange
      obtain ⟨hHtA, hiHtF, hHtval⟩ := hHt_spec t ht
      have hsu_ne : e.symm ⟨t, ht⟩ ≠ e.symm ⟨u, hu⟩ := by
        intro hEq
        have hFinEq : (⟨t, ht⟩ : Fin p) = ⟨u, hu⟩ := e.symm.injective hEq
        have htu : t = u := congrArg Fin.val hFinEq
        exact htJ (htu ▸ huJ)
      have hHBu : Ht t ∈ B (e.symm ⟨u, hu⟩) := by
        have htmp := hQn_sub_B u hu hHu
        exact htmp
      exact (not_mem_minimal_slice_of_fix_ne D hiD hsu_ne (hB_min (e.symm ⟨u, hu⟩))
        hiHtF hHtval) hHBu
    have hHt_inj : Set.InjOn Ht (↑(Finset.range p \ J) : Set ℕ) := by
      intro t ht u hu hEq
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_range] at ht hu
      obtain ⟨htlt, _⟩ := ht
      obtain ⟨hult, _⟩ := hu
      obtain ⟨_, hiHtF, hHtval⟩ := hHt_spec t htlt
      obtain ⟨_, hiHuF, hHuval⟩ := hHt_spec u hult
      have hvEq := congrArg (fun H : Subcube ι S =>
        if h : i ∈ H.F then some (H.v i h) else none) hEq
      have hsome : some ((Ht t).v i hiHtF) = some ((Ht u).v i hiHuF) := by
        simpa [hiHtF, hiHuF] using hvEq
      have hv : (Ht t).v i hiHtF = (Ht u).v i hiHuF := by
        injection hsome
      have hsEq : e.symm ⟨t, htlt⟩ = e.symm ⟨u, hult⟩ := by
        exact hHtval.symm.trans (hv.trans hHuval)
      have hFinEq : (⟨t, htlt⟩ : Fin p) = ⟨u, hult⟩ := e.symm.injective hsEq
      simpa using congrArg Fin.val hFinEq
    have hExtra_card : Extra.card = p - J.card := by
      change ((Finset.range p \ J).image Ht).card = p - J.card
      rw [Finset.card_image_of_injOn hHt_inj]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJ_sub_range]
      simp
    have hQunion_card : (J.biUnion Qn).card = ∑ t ∈ J, (Qn t).card := by
      apply Finset.card_biUnion
      intro t htJ u huJ htu
      have ht : t < p := Finset.mem_range.mp (Finset.mem_filter.mp htJ).1
      have hu : u < p := Finset.mem_range.mp (Finset.mem_filter.mp huJ).1
      exact hQn_disjoint t u ht hu htu
    have hQunion_sub_Good : J.biUnion Qn ⊆ A.filter (fun H => ¬ (H.F \ D.F) ⊆ I) := by
      intro H hH
      rw [Finset.mem_biUnion] at hH
      obtain ⟨t, htJ, hHt⟩ := hH
      have htRange : t ∈ Finset.range p := (Finset.mem_filter.mp htJ).1
      have ht : t < p := Finset.mem_range.mp htRange
      rw [hQn_eq t ht] at hHt
      have hHB : H ∈ B (e.symm ⟨t, ht⟩) := (Finset.mem_filter.mp hHt).1
      have hHnot : ¬ (H.F \ (D.fix i hiD (e.symm ⟨t, ht⟩)).F ⊆ In t) :=
        (Finset.mem_filter.mp hHt).2
      refine Finset.mem_filter.mpr ⟨hB_sub _ hHB, ?_⟩
      intro hsubI
      apply hHnot
      intro j hj
      have hjH : j ∈ H.F := (Finset.mem_sdiff.mp hj).1
      have hjNotDt : j ∉ (D.fix i hiD (e.symm ⟨t, ht⟩)).F := (Finset.mem_sdiff.mp hj).2
      have hjNotDF : j ∉ D.F := by
        intro hjDF
        apply hjNotDt
        change j ∈ insert i D.F
        exact Finset.mem_insert_of_mem hjDF
      have hjRel : j ∈ H.F \ D.F := Finset.mem_sdiff.mpr ⟨hjH, hjNotDF⟩
      have hjI : j ∈ I := hsubI hjRel
      change j ∈ R t ∩ Tn t
      rw [Finset.mem_inter]
      refine ⟨hI_sub_R t hjI, ?_⟩
      have hTn : Tn t =
          fixedCoordsOn (D.fix i hiD (e.symm ⟨t, ht⟩)) (B (e.symm ⟨t, ht⟩)) := by
        simp [Tn, ht]
      rw [hTn, mem_fixedCoordsOn_iff]
      exact ⟨H, hHB, hjH, hjNotDt⟩
    have hGood_lower : (∑ t ∈ J, (Qn t).card) + (p - J.card) ≤
        (A.filter (fun H => ¬ (H.F \ D.F) ⊆ I)).card := by
      have hsub : (J.biUnion Qn) ∪ Extra ⊆ A.filter (fun H => ¬ (H.F \ D.F) ⊆ I) :=
        Finset.union_subset hQunion_sub_Good hExtra_sub_Good
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hExtra_disj_Q.symm] at hcard
      rw [hQunion_card, hExtra_card] at hcard
      exact hcard
    have hJle : J.card ≤ p := by
      simpa using Finset.card_le_card hJ_sub_range
    have hBound : (∑ j ∈ (F.erase i) \ I, (Fintype.card (S j) - 1)) + p ≤
        (A.filter (fun H => ¬ (H.F \ D.F) ⊆ I)).card := by
      have hEq : (∑ j ∈ (F.erase i) \ I, (Fintype.card (S j) - 1)) + p =
          ((∑ j ∈ (F.erase i) \ I, (Fintype.card (S j) - 1)) + J.card) + (p - J.card) := by
        omega
      rw [hEq]
      exact le_trans (Nat.add_le_add_right hQsum_ge (p - J.card)) hGood_lower
    have hFinalEq :
        (∑ j ∈ F \ I, (Fintype.card (S j) - 1)) + 1 =
          (∑ j ∈ (F.erase i) \ I, (Fintype.card (S j) - 1)) + p := by
      have hsum_split : F \ I = insert i ((F.erase i) \ I) := by
        ext j
        constructor
        · intro hj
          rw [Finset.mem_sdiff] at hj
          obtain ⟨hjF, hjI⟩ := hj
          rw [Finset.mem_insert]
          by_cases hji : j = i
          · exact Or.inl hji
          · exact Or.inr (by
              rw [Finset.mem_sdiff, Finset.mem_erase]
              exact ⟨⟨hji, hjF⟩, hjI⟩)
        · intro hj
          rw [Finset.mem_insert] at hj
          rcases hj with rfl | hj
          · exact Finset.mem_sdiff.mpr ⟨hiF, hiI⟩
          · rw [Finset.mem_sdiff] at hj
            obtain ⟨hjErase, hjI⟩ := hj
            rw [Finset.mem_erase] at hjErase
            obtain ⟨hji, hjF⟩ := hjErase
            exact Finset.mem_sdiff.mpr ⟨hjF, hjI⟩
      have hnotmem : i ∉ (F.erase i) \ I := by
        simp [Finset.mem_sdiff, Finset.mem_erase]
      rw [hsum_split, Finset.sum_insert hnotmem]
      have hwi : Fintype.card (S i) - 1 = p - 1 := rfl
      rw [hwi]
      omega
    change (∑ j ∈ F \ I, (Fintype.card (S j) - 1)) + 1 ≤
      (A.filter (fun H => ¬ (H.F \ D.F) ⊆ I)).card
    rw [hFinalEq]
    exact hBound

theorem simpson_geometric (A : Finset (Subcube ι S)) (hA : IsMinimalCover A)
    (I : Finset ι) (hI : I ⊂ fixedCoords A) :
    ∑ i ∈ fixedCoords A \ I, (Fintype.card (S i) - 1) + 1
      ≤ (A.filter (fun H => ¬ H.F ⊆ I)).card := by
  have hI' : I ⊂ fixedCoordsOn topCube A := by simpa [fixedCoordsOn_topCube] using hI
  have hA' : IsMinimalCoverOn topCube A := (isMinimalCoverOn_topCube_iff A).mpr hA
  have h := simpson_box_aux (fixedCoordsOn topCube A).card topCube A rfl hA' I hI'
  rw [fixedCoordsOn_topCube] at h
  simpa [topCube] using h

end GeometricSimpson

#print axioms simpson_geometric

end Erdos7
