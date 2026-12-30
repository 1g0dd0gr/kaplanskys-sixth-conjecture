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

public import LeanK6.Moduli.MarkedSpheres.Vertices

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

theorem Tree.Vertex.lt_iff {C : Tree m} {S T : C.Vertex} :
    S.val ⊂ T.val ↔ S.val ⊆ T.val ∧ ¬ T.val ⊆ S.val := Iff.rfl

theorem Tree.parent_is {C : Tree m} {V : C.Node} {U : C.Vertex}
    (proper : V.val.val ⊂ U.val) (least : ∀ T : C.Vertex, V.val.val ⊂ T.val → U.val ⊆ T.val) :
    C.parent V = U :=
  Subtype.ext (Subset.antisymm (C.parent_le V proper) (least _ (C.parent_above V)))

namespace Grafted
variable {t s n a : ℕ} {J : Join t s n a}
  {C : Tree t} {D : Tree s} {G : Tree n} {i j : Fin n} (h : Grafted J C D G)
include h

theorem outside_lt {U V : C.Vertex} :
    (h.outside U).val ⊂ (h.outside V).val ↔ U.val ⊂ V.val := by
  simp only [Tree.Vertex.lt_iff,h.outside_le]

theorem inside_lt {U V : D.Vertex} :
    (h.inside U).val ⊂ (h.inside V).val ↔ U.val ⊂ V.val := by
  simp only [Tree.Vertex.lt_iff,h.inside_le]

def outNode (h : Grafted J C D G) (U : C.Node) : G.Node :=
  ⟨h.outside U.val,fun e => (h.outside_lt.mpr (C.parent_above U)).2
    (by rw [e]; exact subset_univ _)⟩

def inNode (h : Grafted J C D G) (ht : 2 ≤ t) (U : D.Vertex) : G.Node :=
  ⟨h.inside U,fun e => h.no_overlap (C.top ht) U (by rw [e]; exact subset_univ _)⟩

theorem outside_parent (U : C.Node) : G.parent (h.outNode U) = h.outside (C.parent U) := by
  refine Tree.parent_is (h.outside_lt.mpr (C.parent_above U)) ?_
  intro T e
  rcases h.all_vertices T with ⟨V,rfl⟩ | ⟨V,rfl⟩
  · exact h.outside_le.mpr (C.parent_le U (h.outside_lt.mp e))
  exact (h.no_overlap U.val V e.1).elim

theorem inside_parent (ht : 2 ≤ t) (U : D.Node) :
    G.parent (h.inNode ht U.val) = h.inside (D.parent U) := by
  refine Tree.parent_is (h.inside_lt.mpr (D.parent_above U)) ?_
  intro T e
  rcases h.all_vertices T with ⟨V,rfl⟩ | ⟨V,rfl⟩
  · exact (h.inside_outer _ V).mpr ((h.inside_outer U.val V).mp e.1)
  exact h.inside_le.mpr (D.parent_le U (h.inside_lt.mp e))

theorem seam_parent (ht : 2 ≤ t) (hs : 2 ≤ s) :
    G.parent (h.inNode ht (D.top hs)) = h.outside (C.leaf ht ⟨a,J.mark⟩) := by
  refine Tree.parent_is ⟨(h.inside_outer _ _).mpr (C.mem_leaf ht _),h.no_overlap _ _⟩ ?_
  intro T e
  rcases h.all_vertices T with ⟨V,rfl⟩ | ⟨V,rfl⟩
  · exact h.outside_le.mpr (C.leaf_le ht ((h.inside_outer (D.top hs) V).mp e.1))
  exact (e.2 (h.inside_le.mpr (subset_univ _))).elim

theorem top_eq (ht : 2 ≤ t) (hn : 2 ≤ n) : G.top hn = h.outside (C.top ht) := by
  apply Subtype.ext
  change univ = outerSet J univ
  ext i
  simp

theorem outside_leaf (ht : 2 ≤ t) (hn : 2 ≤ n) (q : i ∉ run n a s) :
    G.leaf hn i = h.outside (C.leaf ht (J.out i)) := by
  have u := G.mem_leaf hn i
  rcases h.all_vertices (G.leaf hn i) with ⟨V,e⟩ | ⟨V,e⟩
  · rw [e] at u ⊢
    apply Subtype.ext
    apply Subset.antisymm
    · rw [← e]
      exact G.leaf_le hn (mem_outerSet.mpr (C.mem_leaf ht _))
    exact h.outside_le.mpr (C.leaf_le ht (mem_outerSet.mp u))
  rw [e] at u
  exact (q (mem_innerSet.mp u).1).elim

theorem inside_leaf (hs : 2 ≤ s) (hn : 2 ≤ n) (q : i ∈ run n a s) :
    G.leaf hn i = h.inside (D.leaf hs (J.into i)) := by
  have u := G.mem_leaf hn i
  have le : (G.leaf hn i).val ⊆ (h.inside (D.leaf hs (J.into i))).val :=
    G.leaf_le hn (mem_innerSet.mpr ⟨q,D.mem_leaf hs _⟩)
  refine Subtype.ext (Subset.antisymm le ?_)
  rcases h.all_vertices (G.leaf hn i) with ⟨V,e⟩ | ⟨V,e⟩
  · rw [e] at le
    exact (h.no_overlap _ _ le).elim
  rw [e] at u ⊢
  exact h.inside_le.mpr (D.leaf_le hs (mem_innerSet.mp u).2)

end Grafted

end LeanK6.Divisibility.Moduli
end
