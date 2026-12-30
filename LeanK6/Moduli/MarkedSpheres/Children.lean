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

public import LeanK6.Moduli.MarkedSpheres.Anchors

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Tree

variable {C : Tree m} {V W : C.Node} {U : C.Vertex} {i j : Fin m}

theorem parent_class (hi : i ∈ V.val.val) (hj : j ∈ (C.parent V).val)
    (e : C.point (C.parent V).val i = C.point (C.parent V).val j) : j ∈ V.val.val := by
  by_contra out
  have ne : i ≠ j := fun eq => out (eq ▸ hi)
  have f := C.fork ne
  have sub := (C.nested V.val.property f.vertex hi f.left).resolve_right fun l => out (l f.right)
  have up := C.parent_le V (T:=⟨_,f.vertex⟩) ⟨sub,fun l => out (l f.right)⟩
  have le := f.le (C.parent V).property ((C.parent_above V).1 hi) hj
  have eq := Subset.antisymm le up
  exact f.split (by rw [eq];exact e)

theorem canonical_base (V : C.Node) : Canonical (C.parent V) (first V.val) :=
  ⟨(C.parent_above V).1 (first_mem _),
    fun _ hj e => first_le (parent_class (first_mem _) hj e.symm)⟩

theorem rep_parent (h : i ∈ V.val.val) : representative (C.parent V) i = first V.val :=
  (canonical_rep ((C.parent_above V).1 h)).unique (canonical_base V)
    ((rep_pos ((C.parent_above V).1 h)).trans
      (C.constant V.val.property (C.parent V).property (C.parent_above V) h (first_mem _)))

theorem branch_unique {S T : C.Node} (e : C.parent S = C.parent T)
    (hi : i ∈ S.val.val) (hj : i ∈ T.val.val) : S = T := by
  have L : S.val.val ⊆ T.val.val := fun j h => parent_class hj
    (e ▸ (C.parent_above S).1 h) (by rw [← e]; exact C.constant S.val.property (C.parent S).property (C.parent_above S) hi h)
  have R : T.val.val ⊆ S.val.val := fun j h => parent_class hi
    (e.symm ▸ (C.parent_above T).1 h) (by rw [e]; exact C.constant T.val.property (C.parent T).property (C.parent_above T) hj h)
  exact Subtype.ext (Subtype.ext (Subset.antisymm L R))

theorem bridge {T : C.Vertex} (h : T.val ⊂ U.val) :
    ∃ V : C.Node, C.parent V = U ∧ T.val ⊆ V.val.val := by
  let F := C.vertices.filter fun X => T.val ⊆ X ∧ X ⊂ U.val
  obtain ⟨S,hS,maximal⟩ := exists_max_image F card
    ⟨_,mem_filter.mpr ⟨T.property,Subset.refl _,h⟩⟩
  obtain ⟨v,le,lt⟩ := mem_filter.mp hS
  let V : C.Node := ⟨⟨S,v⟩,fun eq => lt.2 (by change S = _ at eq; rw [eq]; exact subset_univ _)⟩
  have sub := C.parent_le V (T:=U) lt
  refine ⟨V,?_,le⟩
  by_contra ne
  have l := ssubset_of_subset_of_ne sub (fun e => ne (Subtype.ext e))
  have up : S ⊂ (C.parent V).val := C.parent_above V
  exact (not_lt.mpr (maximal _ (mem_filter.mpr
    ⟨(C.parent V).property,Subset.trans le up.1,l⟩))) (card_lt_card up)

def Descendant (U : C.Vertex) (i : Fin m) (V : C.Node) : Prop :=
  C.parent V = U ∧ i ∈ V.val.val

theorem branch_single (hi : i ∈ U.val) (none : ¬ ∃ V, Descendant U i V) :
    representative U i = i := by
  by_contra ne
  have f := C.fork ne
  have small : C.join (representative U i) i ⊂ U.val :=
    ssubset_of_subset_of_ne (f.le U.property (rep_in hi) hi)
      (fun e => f.split (by rw [e];exact rep_pos hi))
  obtain ⟨V,hV,sub⟩ := bridge (T:=⟨_,f.vertex⟩) (U:=U) small
  exact none ⟨V,hV,sub f.right⟩

end Tree

end LeanK6.Divisibility.Moduli
end
