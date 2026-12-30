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

public import LeanK6.Rigidity.Cohomology.CoverCohomology
public import LeanK6.Rigidity.Cohomology.FlabbyBasic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
A degree-one Čech cocycle with coefficients in a flabby sheaf has a
primitive on the given cover. Extend partial choices of sections by
gluing the required value on the overlaps, then using flabbiness.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open TopologicalSpace Opposite

namespace LeanK6.PeriodMaps.Sphere.Geo.Derived

universe u
set_option maxHeartbeats 630000
set_option synthInstance.maxHeartbeats 85000
set_option synthInstance.maxSize 2400
set_option maxRecDepth 4700

variable {X A : Type u} [TopologicalSpace X]
  {F : Sh X} {U : A → Opens X} {c : Pair F U}

namespace Primitive

abbrev Entry (F : Sh X) (U : A → Opens X) := Σ a, Sec F (U a)

/-- The prescribed coboundary equation on each common subopen. -/
def Match (c : Pair F U) (a b : Entry F U) : Prop :=
  ∀ (V : Opens X) (ha : V ≤ U a.1) (hb : V ≤ U b.1),
    res F (le_inf ha hb) (c a.1 b.1) + res F hb b.2 = res F ha a.2

theorem diagonal (hc : Closed F U c) (a : A) (V : Opens X) (ha : V ≤ U a) :
    res F (le_inf ha ha) (c a a) = 0 := by
  have h := hc a a a V ha ha ha
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem refl (hc : Closed F U c) (a : Entry F U) : Match c a a := by
  intro V ha hb
  rw [diagonal hc _ V ha, zero_add]

theorem symm (hc : Closed F U c) {a b : Entry F U} (h : Match c a b) : Match c b a := by
  intro V hb ha
  rw [← h V ha hb, ← add_assoc, hc _ _ _ _ hb ha hb, diagonal hc _ V hb, zero_add]

def Good (c : Pair F U) (S : Set (Entry F U)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, Match c a b

theorem maximal (c : Pair F U) : ∃ S, Maximal (Good c) S := by
  apply zorn_subset {S | Good c S}
  intro C hC chain
  refine ⟨⋃₀ C, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
  intro a ha b hb
  obtain ⟨P, hp, hap⟩ := Set.mem_sUnion.mp ha
  obtain ⟨Q, hq, hbq⟩ := Set.mem_sUnion.mp hb
  rcases chain.total hp hq with h|h
  · exact (show Good c Q from hC hq) a (h hap) b hbq
  · exact (show Good c P from hC hp) a hap b (h hbq)

theorem extend (hc : Closed F U c) (fl : Flabby F)
    {S : Set (Entry F U)} (hS : Good c S) (a : A) :
    ∃ t : Sec F (U a), ∀ b ∈ S, Match c ⟨a, t⟩ b := by
  let V (b : S) := U a ⊓ U b.val.1
  let w (b : S) : Sec F (V b) :=
    c a b.val.1 + res F inf_le_right b.val.2
  have agree (b d : S) (W : Opens X) (hb : W ≤ V b) (hd : W ≤ V d) :
      res F hb (w b) = res F hd (w d) := by
    have ha : W ≤ U a := hb.trans inf_le_left
    have hb' : W ≤ U b.val.1 := hb.trans inf_le_right
    have hd' : W ≤ U d.val.1 := hd.trans inf_le_right
    have m := hS _ b.property _ d.property W hb' hd'
    unfold w
    rw [map_add, map_add, res_res, res_res, ← m, ← add_assoc, hc _ _ _ W ha hb' hd']
  let k (b : S) := homOfLE (le_iSup V b)
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing' (X := TopCat.of X)
    (C := AddCommGrpCat.{u}) F V (iSup V) k le_rfl w
    (fun b d => agree b d _ inf_le_left inf_le_right)
  have sub : iSup V ≤ U a := iSup_le fun _ => inf_le_left
  obtain ⟨t, ht⟩ := fl sub s
  refine ⟨t, ?_⟩
  intro b hb W ha h
  let d : S := ⟨b, hb⟩
  have e : res F (le_iSup V d) (res F sub t) = w d := by rw [ht]; exact hs d
  have eq := congrArg (res F (show W ≤ V d from le_inf ha h)) e
  unfold w at eq
  rw [res_res, res_res, map_add, res_res] at eq
  exact eq.symm

theorem total (hc : Closed F U c) (fl : Flabby F)
    {S : Set (Entry F U)} (hS : Maximal (Good c) S) (a : A) :
    ∃ t : Sec F (U a), (⟨a, t⟩ : Entry F U) ∈ S := by
  obtain ⟨t, ht⟩ := extend hc fl hS.1 a
  let e : Entry F U := ⟨a, t⟩
  have ins : Good c (insert e S) := by
    intro b hb d hd
    rcases Set.mem_insert_iff.mp hb with rfl|hb
    · rcases Set.mem_insert_iff.mp hd with rfl|hd
      · exact refl hc _
      · exact ht _ hd
    · rcases Set.mem_insert_iff.mp hd with rfl|hd
      · exact symm hc (ht _ hb)
      · exact hS.1 b hb d hd
  exact ⟨t, (hS.2 ins (Set.subset_insert e S)) (Set.mem_insert e S)⟩

end Primitive

theorem flabby_coboundary (fl : Flabby F) (hc : Closed F U c) :
    Coboundary F U c := by
  obtain ⟨S, hS⟩ := Primitive.maximal c
  choose v hv using Primitive.total hc fl hS
  refine ⟨v, fun a b => eq_sub_iff_add_eq.mpr ?_⟩
  have e := hS.1 _ (hv a) _ (hv b) (U a ⊓ U b) inf_le_left inf_le_right
  have h : res F le_rfl (c a b) + res F inf_le_right (v b) = res F inf_le_left (v a) := e
  rwa [res_id] at h

end LeanK6.PeriodMaps.Sphere.Geo.Derived
