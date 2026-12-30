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

public import LeanK6.Moduli.MarkedSpheres.Clusters

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Grafted
variable {t s n a : ℕ} {J : Join t s n a}
  {C : Tree t} {D : Tree s} {G : Tree n} {i j : Fin n} (h : Grafted J C D G)
include h

theorem outer_fork (U : C.Vertex) : ∃ i j, ¬ (i ∈ run n a s ∧ j ∈ run n a s) ∧
    C.Fork U.val (J.out i) (J.out j) ∧ G.Fork (outerSet J U.val) i j := by
  obtain ⟨k,l,f⟩ := C.at_vertex U.property
  obtain ⟨i,rfl⟩ := out_onto J k
  obtain ⟨j,rfl⟩ := out_onto J l
  have ne : i ≠ j := fun e => f.ne (congrArg _ e)
  have q : ¬ (i ∈ run n a s ∧ j ∈ run n a s) := fun b => f.ne (J.out_same b.1 b.2)
  refine ⟨i,j,q,f,?_⟩
  rw [← f.join_eq,← h.outer_join ne q]
  exact G.fork ne

theorem inner_fork (U : D.Vertex) : ∃ i j, i ∈ run n a s ∧ j ∈ run n a s ∧
    D.Fork U.val (J.into i) (J.into j) ∧ G.Fork (innerSet J U.val) i j := by
  obtain ⟨k,l,f⟩ := D.at_vertex U.property
  obtain ⟨i,hi,rfl⟩ := into_onto J k
  obtain ⟨j,hj,rfl⟩ := into_onto J l
  have ne : i ≠ j := fun e => f.ne (congrArg _ e)
  refine ⟨i,j,hi,hj,f,?_⟩
  rw [← f.join_eq,← h.inner_join ne hi hj]
  exact G.fork ne

def outside (h : Grafted J C D G) (U : C.Vertex) : G.Vertex :=
  ⟨outerSet J U.val,by
    obtain ⟨i,j,_,_,f⟩ := h.outer_fork U
    exact f.vertex⟩

def inside (h : Grafted J C D G) (U : D.Vertex) : G.Vertex :=
  ⟨innerSet J U.val,by
    obtain ⟨i,j,_,_,_,f⟩ := h.inner_fork U
    exact f.vertex⟩

theorem all_vertices (T : G.Vertex) : (∃ U, T = h.outside U) ∨ (∃ U, T = h.inside U) := by
  obtain ⟨i,j,f⟩ := G.at_vertex T.property
  by_cases q : i ∈ run n a s ∧ j ∈ run n a s
  · have e := D.fork (J.into_ne f.ne q.1 q.2)
    exact .inr ⟨⟨_,e.vertex⟩,Subtype.ext (f.join_eq.symm.trans (h.inner_join f.ne q.1 q.2))⟩
  have e := C.fork (J.out_ne f.ne q)
  exact .inl ⟨⟨_,e.vertex⟩,Subtype.ext (f.join_eq.symm.trans (h.outer_join f.ne q))⟩

theorem no_overlap (U : C.Vertex) (V : D.Vertex) : ¬ (h.outside U).val ⊆ (h.inside V).val :=
  outer_not_inner J U _

theorem inside_outer (V : D.Vertex) (U : C.Vertex) :
    (h.inside V).val ⊆ (h.outside U).val ↔ (⟨a,J.mark⟩ : Fin t) ∈ U.val := by
  obtain ⟨i,j,f⟩ := D.at_vertex V.property
  exact inner_outer ⟨_,f.left⟩

theorem outside_le {U V : C.Vertex} :
    (h.outside U).val ⊆ (h.outside V).val ↔ U.val ⊆ V.val := outer_order

theorem inside_le {U V : D.Vertex} :
    (h.inside U).val ⊆ (h.inside V).val ↔ U.val ⊆ V.val := inner_order

theorem outside_injective : Function.Injective h.outside :=
  fun _ _ e => Subtype.ext (Subset.antisymm (h.outside_le.mp (congrArg Subtype.val e).subset)
    (h.outside_le.mp (congrArg Subtype.val e.symm).subset))

theorem inside_injective : Function.Injective h.inside :=
  fun _ _ e => Subtype.ext (Subset.antisymm (h.inside_le.mp (congrArg Subtype.val e).subset)
    (h.inside_le.mp (congrArg Subtype.val e.symm).subset))

def components (h : Grafted J C D G) : C.Vertex ⊕ D.Vertex ≃ G.Vertex :=
  Equiv.ofBijective (Sum.elim h.outside h.inside) (by
    constructor
    · rintro (U|U) (V|V) e
      · exact congrArg Sum.inl (h.outside_injective e)
      · exact (h.no_overlap U V (congrArg Subtype.val e).subset).elim
      · exact (h.no_overlap V U (congrArg Subtype.val e.symm).subset).elim
      exact congrArg Sum.inr (h.inside_injective e)
    intro T
    rcases h.all_vertices T with ⟨U,rfl⟩ | ⟨U,rfl⟩
    · exact ⟨.inl U,rfl⟩
    exact ⟨.inr U,rfl⟩)

end Grafted

end LeanK6.Divisibility.Moduli
end
