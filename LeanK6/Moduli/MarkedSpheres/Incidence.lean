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

public import LeanK6.Moduli.MarkedSpheres.Weights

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

variable (C : Tree m) (hm : 2 ≤ m)

def top (hm : 2 ≤ m) : C.Vertex := ⟨univ,C.root hm⟩
abbrev Node (C : Tree m) := {S : C.Vertex // S.val ≠ univ}

def parent (S : C.Node) : C.Vertex :=
  ⟨_,(C.parent_exists S.val.property S.property).choose_spec.1⟩

theorem parent_above (S : C.Node) : S.val.val ⊂ (C.parent S).val :=
  (C.parent_exists S.val.property S.property).choose_spec.2.1

theorem parent_le (S : C.Node) {T : C.Vertex} (h : S.val.val ⊂ T.val) :
    (C.parent S).val ⊆ T.val :=
  (C.parent_exists S.val.property S.property).choose_spec.2.2 _ T.property h

include hm in
theorem hasLeaf (i : Fin m) :
    ∃ V : C.Vertex, i ∈ V.val ∧ ∀ W : C.Vertex, i ∈ W.val → V.val ⊆ W.val := by
  let F := C.vertices.filter fun S => i ∈ S
  obtain ⟨S,hS,minimal⟩ := exists_min_image F card ⟨univ,mem_filter.mpr ⟨C.root hm,mem_univ i⟩⟩
  obtain ⟨hs,hi⟩ := mem_filter.mp hS
  refine ⟨⟨S,hs⟩,hi,fun W hW => ?_⟩
  rcases C.nested hs W.property hi hW with sub|sub
  · exact sub
  exact (eq_of_subset_of_card_le sub (minimal W.val (mem_filter.mpr ⟨W.property,hW⟩))).symm.subset

def leaf (hm : 2 ≤ m) (i : Fin m) : C.Vertex := (C.hasLeaf hm i).choose

theorem mem_leaf (i : Fin m) : i ∈ (C.leaf hm i).val :=
  (C.hasLeaf hm i).choose_spec.1

theorem leaf_le {i : Fin m} {V : C.Vertex} (h : i ∈ V.val) :
    (C.leaf hm i).val ⊆ V.val := (C.hasLeaf hm i).choose_spec.2 V h

theorem leaf_iff (i : Fin m) (V : C.Vertex) : (C.leaf hm i).val ⊆ V.val ↔ i ∈ V.val :=
  ⟨fun h => h (C.mem_leaf hm i),fun h => C.leaf_le hm h⟩

theorem edge_cut (U V : C.Vertex) :
    (U.val ⊆ V.val ∧ ¬ (∃ h : U.val ≠ univ, (C.parent ⟨U,h⟩).val ⊆ V.val)) ↔ U = V := by
  constructor
  · rintro ⟨sub,hn⟩
    by_contra ne
    have lt := ssubset_of_subset_of_ne sub (fun e => ne (Subtype.ext e))
    have h : U.val ≠ univ := fun e => lt.2 (e.symm ▸ subset_univ V.val)
    exact hn ⟨h,C.parent_le ⟨U,h⟩ (T:=V) lt⟩
  · rintro rfl
    exact ⟨fun _ h => h,fun ⟨h,k⟩ => (C.parent_above ⟨U,h⟩).2 k⟩

theorem fork_below {i j : Fin m} {S : Cluster m} (f : C.Fork S i j) (V : C.Vertex) :
    S ⊆ V.val ↔ i ∈ V.val ∧ j ∈ V.val :=
  ⟨fun h => ⟨h f.left,h f.right⟩,fun h => f.le V.property h.1 h.2⟩

end Tree

end LeanK6.Divisibility.Moduli
end
