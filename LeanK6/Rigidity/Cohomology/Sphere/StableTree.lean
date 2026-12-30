/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.Rigidity.Cohomology.Sphere.Rings

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Stabilizing the prefix tree of separated Taylor jets (§4.6)

A vertex is a **set of marks**, so consecutive equal prefixes represent only
one vertex.  Its last occurrence is the depth at which its children separate.
For an internal edge the original levels form a left-open, right-closed
interval, including the depth of the lower vertex.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData

open scoped Classical

variable {J : Type} [Fintype J] {z : J → ℂ → ℂ} (T : ExpansionData z)

/-- Internal vertices, retaining one copy of each nontrivial branch. -/
def Active (C : Finset J) : Prop :=
  2 ≤ C.card ∧ ∃ k ≤ T.degree, ∃ i : J, T.branch k i = C

/-- The original levels occupied by a cluster before suppressing repetitions. -/
def branchLevels (C : Finset J) : Finset ℕ :=
  (Finset.range (T.degree + 1)).filter fun k => ∃ i : J, T.branch k i = C

/-- Last occupied level, used only at active vertices. -/
def splitDepth (C : Finset J) : ℕ :=
  (T.branchLevels C).sup id

/-- The image discards repeated representatives of the same child. -/
def children (C : Finset J) : Finset (Finset J) :=
  C.image (T.branch (T.splitDepth C + 1))

/-- The child may be an internal vertex or a marked leaf. -/
structure Parent (P C : Finset J) : Prop where
  active : T.Active P
  child : C ∈ T.children P

variable {C D P Q : Finset J} {i j : J} {k m n : ℕ}

theorem branch_zero (i : J) : T.branch 0 i = Finset.univ := by
  ext j
  simp [same]

theorem branch_recenter (h : T.branch k i = C) (hj : j ∈ C) :
    T.branch k j = C := by
  have hm : j ∈ T.branch k i := by rw [h]; exact hj
  exact (T.branch_eq (T.branch_mem.mp hm) le_rfl).symm.trans h

theorem branch_antitone (i : J) (h : k ≤ m) : T.branch m i ⊆ T.branch k i :=
  (T.hierarchy (i := i) (j := i) h).resolve_left fun hd =>
    Finset.disjoint_left.mp hd (T.own k i) (T.own m i)

theorem branch_between (ha : T.branch k i = C) (hb : T.branch m i = C)
    (l : k ≤ n) (r : n ≤ m) : T.branch n i = C := by
  apply Finset.Subset.antisymm
  · rw [← ha]
    exact T.branch_antitone i l
  · rw [← hb]
    exact T.branch_antitone i r

/-- The branch bound holds at any level. -/
theorem branch_le_degree (hc : 2 ≤ C.card) (h : T.branch k i = C) :
    k ≤ T.degree := by
  by_contra! hlt
  have hs := T.branch_antitone i (Nat.succ_le_of_lt hlt)
  rw [T.singleton_leaf, h] at hs
  have hcard := Finset.card_le_card hs
  rw [Finset.card_singleton] at hcard
  omega

theorem mem_branchLevels : k ∈ T.branchLevels C ↔
    k ≤ T.degree ∧ ∃ i : J, T.branch k i = C := by
  simp only [branchLevels, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

variable {T}

theorem Active.nonempty (hC : T.Active C) : C.Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hC.1)

theorem Active.levels_nonempty (hC : T.Active C) : (T.branchLevels C).Nonempty := by
  obtain ⟨k, hk, hi⟩ := hC.2
  exact ⟨k, T.mem_branchLevels.mpr ⟨hk, hi⟩⟩

theorem Active.splitDepth_mem (hC : T.Active C) : T.splitDepth C ∈ T.branchLevels C := by
  obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup _ hC.levels_nonempty id
  unfold splitDepth
  rw [he]
  exact hk

theorem Active.splitDepth_le (hC : T.Active C) : T.splitDepth C ≤ T.degree :=
  (T.mem_branchLevels.mp hC.splitDepth_mem).1

theorem Active.branch_splitDepth (hC : T.Active C) (hi : i ∈ C) :
    T.branch (T.splitDepth C) i = C := by
  obtain ⟨j, hj⟩ := (T.mem_branchLevels.mp hC.splitDepth_mem).2
  exact T.branch_recenter hj hi

theorem Active.le_splitDepth (hC : T.Active C) (h : T.branch k i = C) :
    k ≤ T.splitDepth C :=
  Finset.le_sup (f := id) (T.mem_branchLevels.mpr ⟨T.branch_le_degree hC.1 h, i, h⟩)

theorem Active.splitDepth_greatest (hC : T.Active C) :
    IsGreatest {k : ℕ | k ≤ T.degree ∧ ∃ i : J, T.branch k i = C} (T.splitDepth C) := by
  refine ⟨T.mem_branchLevels.mp hC.splitDepth_mem, ?_⟩
  rintro k ⟨_, i, he⟩
  exact hC.le_splitDepth he

theorem Active.splitDepth_eq_of_split (hC : T.Active C)
    (h : T.branch k i = C) (hn : T.branch (k + 1) i ≠ C) : T.splitDepth C = k := by
  refine le_antisymm ?_ (hC.le_splitDepth h)
  by_contra! hl
  have hi : i ∈ C := by rw [← h]; exact T.own k i
  exact hn (T.branch_between h (hC.branch_splitDepth hi) (Nat.le_succ k) hl)

/-! ## The children partition the vertex -/

theorem Active.child (hC : T.Active C) (hi : i ∈ C) :
    T.Parent C (T.branch (T.splitDepth C + 1) i) :=
  ⟨hC, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩

theorem Parent.witness (h : T.Parent P C) :
    ∃ i ∈ P, T.branch (T.splitDepth P + 1) i = C :=
  Finset.mem_image.mp h.child

theorem Parent.nonempty (h : T.Parent P C) : C.Nonempty := by
  obtain ⟨i, _, he⟩ := h.witness
  exact ⟨i, he ▸ T.own _ i⟩

theorem Parent.branch_eq (h : T.Parent P C) (hi : i ∈ C) :
    T.branch (T.splitDepth P + 1) i = C := by
  obtain ⟨j, _, he⟩ := h.witness
  exact T.branch_recenter he hi

theorem Parent.subset (h : T.Parent P C) : C ⊆ P := by
  obtain ⟨i, hi, he⟩ := h.witness
  have hs := T.branch_antitone i (Nat.le_succ (T.splitDepth P))
  rw [he, h.active.branch_splitDepth hi] at hs
  exact hs

theorem Parent.ssubset (h : T.Parent P C) : C ⊂ P := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨h.subset, ?_⟩
  obtain ⟨i, _, he⟩ := h.witness
  intro e
  exact Nat.not_succ_le_self _ (h.active.le_splitDepth (he.trans e))

theorem Parent.singleton_or_active (h : T.Parent P C) :
    (∃ i : J, C = {i}) ∨ T.Active C := by
  by_cases hc : 2 ≤ C.card
  · obtain ⟨i, _, he⟩ := h.witness
    exact Or.inr ⟨hc, _, T.branch_le_degree hc he, i, he⟩
  · have hp := Finset.card_pos.mpr h.nonempty
    exact Or.inl (Finset.card_eq_one.mp (by omega))

theorem Active.children_disjoint (hC : T.Active C) :
    (↑(T.children C) : Set (Finset J)).PairwiseDisjoint id := by
  intro P hP Q hQ hne
  change Disjoint P Q
  rw [Finset.disjoint_left]
  intro i hi hj
  have hp : T.Parent C P := ⟨hC, hP⟩
  have hq : T.Parent C Q := ⟨hC, hQ⟩
  exact hne ((hp.branch_eq hi).symm.trans (hq.branch_eq hj))

theorem Active.biUnion_children (hC : T.Active C) : (T.children C).biUnion id = C := by
  ext i
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨D, hD, hi⟩
    exact (show T.Parent C D from ⟨hC, hD⟩).subset hi
  · intro hi
    exact ⟨_, (hC.child hi).child, T.own _ i⟩

theorem Active.existsUnique_child (hC : T.Active C) (hi : i ∈ C) :
    ∃! D, D ∈ T.children C ∧ i ∈ D := by
  refine ⟨_, ⟨(hC.child hi).child, T.own _ i⟩, ?_⟩
  rintro D ⟨hD, hj⟩
  exact ((show T.Parent C D from ⟨hC, hD⟩).branch_eq hj).symm

theorem Active.two_le_card_children (hC : T.Active C) : 2 ≤ (T.children C).card := by
  obtain ⟨i, hi⟩ := hC.nonempty
  obtain ⟨j, hj, hj'⟩ := Finset.exists_of_ssubset (hC.child hi).ssubset
  refine Finset.one_lt_card.mpr ⟨_, (hC.child hi).child, _, (hC.child hj).child, ?_⟩
  intro e
  rw [e] at hj'
  exact hj' (T.own _ j)

/-! ## Coefficients at the split label the children -/

theorem Active.mem_child_iff_coeff_eq (hC : T.Active C) (hi : i ∈ C) (hj : j ∈ C) :
    j ∈ T.branch (T.splitDepth C + 1) i ↔
      T.coeff i (T.splitDepth C) = T.coeff j (T.splitDepth C) := by
  rw [branch_mem]
  constructor
  · exact fun hs => hs _ (Nat.lt_succ_self _)
  · intro e d hd
    rcases (Nat.le_of_lt_succ hd).eq_or_lt with rfl | hlt
    · exact e
    · have hm : j ∈ T.branch (T.splitDepth C) i := by
        rw [hC.branch_splitDepth hi]
        exact hj
      exact T.branch_mem.mp hm d hlt

theorem Active.child_eq_iff_coeff_eq (hC : T.Active C) (hi : i ∈ C) (hj : j ∈ C) :
    T.branch (T.splitDepth C + 1) i = T.branch (T.splitDepth C + 1) j ↔
      T.coeff i (T.splitDepth C) = T.coeff j (T.splitDepth C) := by
  rw [← hC.mem_child_iff_coeff_eq hi hj]
  constructor
  · intro e
    rw [e]
    exact T.own _ j
  · exact fun hm => T.branch_eq (T.branch_mem.mp hm) le_rfl

theorem Parent.eq_iff_coeff_eq (h : T.Parent P C) (h' : T.Parent P D)
    (hi : i ∈ C) (hj : j ∈ D) :
    C = D ↔ T.coeff i (T.splitDepth P) = T.coeff j (T.splitDepth P) := by
  have e := h.active.child_eq_iff_coeff_eq (h.subset hi) (h'.subset hj)
  rw [h.branch_eq hi, h'.branch_eq hj] at e
  exact e

/-- The common split coefficient on the child, independent of the chosen mark. -/
def Parent.childCoeff (h : T.Parent P C) : ℂ :=
  T.coeff (Classical.choose h.nonempty) (T.splitDepth P)

theorem Parent.childCoeff_eq (h : T.Parent P C) (hi : i ∈ C) :
    h.childCoeff = T.coeff i (T.splitDepth P) :=
  (h.eq_iff_coeff_eq h (Classical.choose_spec h.nonempty) hi).mp rfl

theorem Parent.eq_filter (h : T.Parent P C) :
    C = P.filter (fun j => T.coeff j (T.splitDepth P) = h.childCoeff) := by
  ext i
  rw [Finset.mem_filter]
  constructor
  · exact fun hi => ⟨h.subset hi, (h.childCoeff_eq hi).symm⟩
  · rintro ⟨hi, he⟩
    obtain ⟨j, hj⟩ := h.nonempty
    rw [← h.branch_eq hj, h.active.mem_child_iff_coeff_eq (h.subset hj) hi]
    exact (h.childCoeff_eq hj).symm.trans he.symm

theorem Active.card_children_eq (hC : T.Active C) :
    (T.children C).card = (C.image fun i => T.coeff i (T.splitDepth C)).card := by
  refine Finset.card_bij (fun D hD => (show T.Parent C D from ⟨hC, hD⟩).childCoeff) ?_ ?_ ?_
  · intro D hD
    have h : T.Parent C D := ⟨hC, hD⟩
    obtain ⟨i, hi⟩ := h.nonempty
    exact Finset.mem_image.mpr ⟨i, h.subset hi, (h.childCoeff_eq hi).symm⟩
  · intro D hD E hE e
    have hd : T.Parent C D := ⟨hC, hD⟩
    have he : T.Parent C E := ⟨hC, hE⟩
    change hd.childCoeff = he.childCoeff at e
    exact hd.eq_filter.trans (by rw [e]; exact he.eq_filter.symm)
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨_, (hC.child hi).child, (hC.child hi).childCoeff_eq (T.own _ i)⟩

/-! ## Normalized root and stability -/

section Root

variable (T)
variable (anchors : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card)
include anchors

theorem root_active : T.Active Finset.univ := by
  have hcard : 3 ≤ (Finset.univ : Finset J).card := anchors.trans Finset.card_image_le
  obtain ⟨i, _⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hcard)
  exact ⟨by omega, 0, Nat.zero_le _, i, T.branch_zero i⟩

theorem root_splitDepth : T.splitDepth Finset.univ = 0 := by
  have hroot := T.root_active anchors
  obtain ⟨i, _⟩ := hroot.nonempty
  refine hroot.splitDepth_eq_of_split (T.branch_zero i) ?_
  intro he
  have hall (j : J) : T.coeff i 0 = T.coeff j 0 := by
    have hm : j ∈ T.branch (0 + 1) i := by rw [he]; exact Finset.mem_univ j
    exact T.branch_mem.mp hm 0 (Nat.lt_succ_self _)
  have hle : (Finset.univ.image (fun i => T.coeff i 0)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
    exact (hall j).symm.trans (hall k)
  omega

theorem root_card_children : 3 ≤ (T.children Finset.univ).card := by
  rw [(T.root_active anchors).card_children_eq, T.root_splitDepth anchors]
  exact anchors

/-- Count the incoming edge once at each non-root vertex. -/
theorem stable_valence (hC : T.Active C) :
    3 ≤ (T.children C).card + (if C = Finset.univ then 0 else 1) := by
  split
  · rename_i h
    rw [h, Nat.add_zero]
    exact T.root_card_children anchors
  · exact Nat.succ_le_succ hC.two_le_card_children

end Root

/-! ## Parent at the first occurrence of the child -/

/-- Works even for a singleton, whose first occurrence can be at degree + 1. -/
theorem exists_parent_of_branch (T : ExpansionData z) (h : T.branch k i = C)
    (hne : C ≠ Finset.univ) : ∃ P, T.Parent P C := by
  have ex : ∃ n, T.branch n i = C := ⟨k, h⟩
  have hfirst := Nat.find_spec ex
  have hbefore : ∀ n < Nat.find ex, T.branch n i ≠ C := fun _ hl => Nat.find_min ex hl
  cases e : Nat.find ex with
  | zero =>
    rw [e, T.branch_zero] at hfirst
    exact (hne hfirst.symm).elim
  | succ m =>
    rw [e] at hfirst hbefore
    have hn := hbefore m (Nat.lt_succ_self m)
    have hs : C ⊂ T.branch m i := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, Ne.symm hn⟩
      rw [← hfirst]
      exact T.branch_antitone i (Nat.le_succ _)
    have hc : 2 ≤ (T.branch m i).card := by
      have hpos := Finset.card_pos.mpr (show C.Nonempty from ⟨i, h ▸ T.own k i⟩)
      have hlt := Finset.card_lt_card hs
      omega
    have ha : T.Active (T.branch m i) :=
      ⟨hc, m, T.branch_le_degree hc rfl, i, rfl⟩
    have hd : T.splitDepth (T.branch m i) = m :=
      ha.splitDepth_eq_of_split (i := i) rfl (fun he => hn (he.symm.trans hfirst))
    refine ⟨_, ha, Finset.mem_image.mpr ⟨i, T.own m i, ?_⟩⟩
    rw [hd]
    exact hfirst

/-- Every occurrence is strictly below the parent's last level. -/
theorem Parent.lt_of_branch (h : T.Parent P C) (he : T.branch k i = C) :
    T.splitDepth P < k := by
  by_contra! hle
  have hi : i ∈ C := he ▸ T.own k i
  have hs := T.branch_antitone i hle
  rw [h.active.branch_splitDepth (h.subset hi), he] at hs
  exact (Finset.ssubset_def.mp h.ssubset).2 hs

theorem Parent.unique (h : T.Parent P C) (h' : T.Parent Q C) : P = Q := by
  obtain ⟨i, hi⟩ := h.nonempty
  have hd : T.splitDepth P = T.splitDepth Q :=
    le_antisymm (Nat.le_of_lt_succ (h.lt_of_branch (h'.branch_eq hi)))
      (Nat.le_of_lt_succ (h'.lt_of_branch (h.branch_eq hi)))
  have he := h.active.branch_splitDepth (h.subset hi)
  rw [hd] at he
  exact he.symm.trans (h'.active.branch_splitDepth (h'.subset hi))

theorem Active.exists_parent (hC : T.Active C) (hne : C ≠ Finset.univ) :
    ∃ P, T.Parent P C := by
  obtain ⟨i, hi⟩ := hC.nonempty
  exact T.exists_parent_of_branch (hC.branch_splitDepth hi) hne

theorem Active.existsUnique_parent (hC : T.Active C) (hne : C ≠ Finset.univ) :
    ∃! P, T.Parent P C := by
  obtain ⟨P, h⟩ := hC.exists_parent hne
  exact ⟨P, h, fun _ h' => h'.unique h⟩

theorem no_parent_root (T : ExpansionData z) (P : Finset J) : ¬ T.Parent P Finset.univ :=
  fun h => (Finset.ssubset_def.mp h.ssubset).2 (Finset.subset_univ P)

theorem existsUnique_parent_singleton (T : ExpansionData z)
    (anchors : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card) (i : J) :
    ∃! P, T.Parent P {i} := by
  have hn : ({i} : Finset J) ≠ Finset.univ := by
    intro he
    have hc := (T.root_active anchors).1
    rw [← he, Finset.card_singleton] at hc
    omega
  obtain ⟨P, h⟩ := T.exists_parent_of_branch (T.singleton_leaf i) hn
  exact ⟨P, h, fun _ h' => h'.unique h⟩

/-! ## Internal edges and the exact multiplicity of a repeated prefix -/

theorem Parent.depth_lt (h : T.Parent P C) (hC : T.Active C) :
    T.splitDepth P < T.splitDepth C := by
  obtain ⟨i, hi⟩ := hC.nonempty
  exact h.lt_of_branch (hC.branch_splitDepth hi)

theorem Parent.edgeLength_pos (h : T.Parent P C) (hC : T.Active C) :
    0 < T.splitDepth C - T.splitDepth P :=
  Nat.sub_pos_of_lt (h.depth_lt hC)

/-- The equivalence is for every natural level, including levels past the degree. -/
theorem Parent.branch_iff (h : T.Parent P C) (hC : T.Active C) (hi : i ∈ C) (k : ℕ) :
    T.branch k i = C ↔ T.splitDepth P < k ∧ k ≤ T.splitDepth C := by
  constructor
  · exact fun he => ⟨h.lt_of_branch he, hC.le_splitDepth he⟩
  · rintro ⟨hl, hu⟩
    exact T.branch_between (h.branch_eq hi) (hC.branch_splitDepth hi) hl hu

theorem Parent.levels_eq_Ioc (h : T.Parent P C) (hC : T.Active C) :
    T.branchLevels C = Finset.Ioc (T.splitDepth P) (T.splitDepth C) := by
  ext k
  rw [T.mem_branchLevels, Finset.mem_Ioc]
  constructor
  · rintro ⟨_, i, he⟩
    exact ⟨h.lt_of_branch he, hC.le_splitDepth he⟩
  · intro hk
    obtain ⟨i, hi⟩ := hC.nonempty
    exact ⟨hk.2.trans hC.splitDepth_le, i, (h.branch_iff hC hi k).mpr hk⟩

theorem Parent.card_levels (h : T.Parent P C) (hC : T.Active C) :
    (T.branchLevels C).card = T.splitDepth C - T.splitDepth P := by
  rw [h.levels_eq_Ioc hC, Nat.card_Ioc]

theorem Parent.occurrences_eq_Ioc (h : T.Parent P C) (hC : T.Active C) (hi : i ∈ C) :
    ((Finset.range (T.degree + 1)).filter fun k => T.branch k i = C) =
      Finset.Ioc (T.splitDepth P) (T.splitDepth C) := by
  ext k
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_Ioc,
    h.branch_iff hC hi k]
  exact ⟨fun hk => hk.2, fun hk => ⟨hk.2.trans hC.splitDepth_le, hk⟩⟩

theorem Parent.card_occurrences (h : T.Parent P C) (hC : T.Active C) (hi : i ∈ C) :
    ((Finset.range (T.degree + 1)).filter fun k => T.branch k i = C).card =
      T.splitDepth C - T.splitDepth P := by
  rw [h.occurrences_eq_Ioc hC hi, Nat.card_Ioc]

theorem root_levels (T : ExpansionData z)
    (anchors : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card) :
    T.branchLevels Finset.univ = {0} := by
  have hroot := T.root_active anchors
  apply Finset.eq_singleton_iff_unique_mem.mpr
  constructor
  · rw [← T.root_splitDepth anchors]
    exact hroot.splitDepth_mem
  · intro k hk
    obtain ⟨_, i, hi⟩ := T.mem_branchLevels.mp hk
    exact Nat.eq_zero_of_le_zero ((hroot.le_splitDepth hi).trans_eq (T.root_splitDepth anchors))

/-! ## The parent map reaches the root -/

/-- Total extension, fixing the root. On every proper vertex the parent is unique. -/
def parent (T : ExpansionData z) (C : Finset J) : Finset J :=
  if h : ∃ P, T.Parent P C then Classical.choose h else Finset.univ

theorem parent_root (T : ExpansionData z) : T.parent Finset.univ = Finset.univ := by
  have hn : ¬ ∃ P, T.Parent P Finset.univ := fun ⟨P, h⟩ => T.no_parent_root P h
  exact dite_eq_right hn

theorem Parent.parent_eq (h : T.Parent P C) : T.parent C = P := by
  have he : ∃ Q, T.Parent Q C := ⟨P, h⟩
  rw [parent, dite_eq_left he]
  exact (Classical.choose_spec he).unique h

theorem Active.parent_spec (hC : T.Active C) (hne : C ≠ Finset.univ) :
    T.Parent (T.parent C) C := by
  obtain ⟨P, h⟩ := hC.exists_parent hne
  rw [h.parent_eq]
  exact h

theorem Active.parent_iterate (hC : T.Active C) (hn : T.splitDepth C ≤ n) :
    (T.parent^[n]) C = Finset.univ := by
  induction n generalizing C with
  | zero =>
    by_contra hne
    have hlt := (hC.parent_spec hne).depth_lt hC
    omega
  | succ n ih =>
    by_cases he : C = Finset.univ
    · rw [he]
      exact Function.iterate_fixed T.parent_root _
    · have h := hC.parent_spec he
      rw [Function.iterate_succ_apply]
      exact ih h.active (Nat.le_of_lt_succ ((h.depth_lt hC).trans_le hn))

theorem Active.reaches_root (hC : T.Active C) :
    (T.parent^[T.splitDepth C]) C = Finset.univ :=
  hC.parent_iterate le_rfl

/-- Parent and edge length in a single statement, with the parent relation expanded. -/
theorem Active.existsUnique_parent_interval (hC : T.Active C) (hne : C ≠ Finset.univ) :
    ∃! P, T.Active P ∧ C ∈ T.children P ∧ T.splitDepth P < T.splitDepth C ∧
      (∀ i ∈ C, ∀ k : ℕ, T.branch k i = C ↔ T.splitDepth P < k ∧ k ≤ T.splitDepth C) ∧
      (T.branchLevels C).card = T.splitDepth C - T.splitDepth P ∧
      0 < T.splitDepth C - T.splitDepth P := by
  obtain ⟨P, h⟩ := hC.exists_parent hne
  refine ⟨P, ⟨h.active, h.child, h.depth_lt hC, fun _ hi => h.branch_iff hC hi,
    h.card_levels hC, h.edgeLength_pos hC⟩, ?_⟩
  exact fun Q hQ => (show T.Parent Q C from ⟨hQ.1, hQ.2.1⟩).unique h

/-- Stabilization of the prefix tree, with one vertex per distinct non-singleton branch.
All assertions are about the original sets of marks. -/
theorem stable_tree (T : ExpansionData z)
    (anchors : 3 ≤ (Finset.univ.image (fun i => T.coeff i 0)).card) :
    T.Active Finset.univ ∧ T.splitDepth Finset.univ = 0 ∧
    3 ≤ (T.children Finset.univ).card ∧
    ∀ C, T.Active C →
      IsGreatest {k : ℕ | k ≤ T.degree ∧ ∃ i : J, T.branch k i = C} (T.splitDepth C) ∧
      2 ≤ (T.children C).card ∧
      (↑(T.children C) : Set (Finset J)).PairwiseDisjoint id ∧
      (T.children C).biUnion id = C ∧
      (∀ D ∈ T.children C, D ⊂ C ∧ ((∃ i : J, D = {i}) ∨ T.Active D)) ∧
      (∀ i ∈ C, ∀ j ∈ C,
        T.branch (T.splitDepth C + 1) i = T.branch (T.splitDepth C + 1) j ↔
          T.coeff i (T.splitDepth C) = T.coeff j (T.splitDepth C)) ∧
      (C ≠ Finset.univ → ∃! P, T.Active P ∧ C ∈ T.children P ∧
        T.splitDepth P < T.splitDepth C ∧
        (∀ i ∈ C, ∀ k : ℕ, T.branch k i = C ↔ T.splitDepth P < k ∧ k ≤ T.splitDepth C) ∧
        (T.branchLevels C).card = T.splitDepth C - T.splitDepth P ∧
        0 < T.splitDepth C - T.splitDepth P) ∧
      (T.parent^[T.splitDepth C]) C = Finset.univ := by
  refine ⟨T.root_active anchors, T.root_splitDepth anchors, T.root_card_children anchors, ?_⟩
  intro C hC
  refine ⟨hC.splitDepth_greatest, hC.two_le_card_children, hC.children_disjoint,
    hC.biUnion_children, ?_, fun _ hi _ hj => hC.child_eq_iff_coeff_eq hi hj,
    hC.existsUnique_parent_interval, hC.reaches_root⟩
  intro D hD
  have h : T.Parent C D := ⟨hC, hD⟩
  exact ⟨h.ssubset, h.singleton_or_active⟩


end LeanK6.PeriodMaps.Sphere.Geo.Cluster.ExpansionData
end
