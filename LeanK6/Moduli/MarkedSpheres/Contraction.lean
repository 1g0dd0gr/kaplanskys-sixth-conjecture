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

public import LeanK6.Moduli.MarkedSpheres.Gluing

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

variable {C D : Tree m} {S T : Cluster m} {i j k : Fin m}

def Contraction (C D : Tree m) := D.vertices ⊆ C.vertices

theorem contraction_iff : C.Contraction D ↔ ∀ i j, i ≠ j → C.join i j ⊆ D.join i j := by
  constructor
  · exact fun h i j ne => (C.fork ne).le (h (D.fork ne).vertex) (D.fork ne).left (D.fork ne).right
  intro h S v
  obtain ⟨i,j,f⟩ := D.at_vertex v
  let F := C.vertices.filter fun U => i ∈ U ∧ U ⊆ S
  have start : C.join i j ∈ F := mem_filter.mpr ⟨(C.fork f.ne).vertex,(C.fork f.ne).left,
    f.join_eq ▸ h i j f.ne⟩
  obtain ⟨U,hU,largest⟩ := exists_max_image F card ⟨_,start⟩
  obtain ⟨vU,hi,le⟩ := mem_filter.mp hU
  suffices S ⊆ U from (Subset.antisymm le this) ▸ vU
  intro k hk
  by_contra out
  have ne : i ≠ k := fun e => out (e ▸ hi)
  have g := C.fork ne
  have small : C.join i k ⊆ S :=
    Subset.trans (h i k ne) ((D.fork ne).le v f.left hk)
  have sub := (C.nested vU g.vertex hi g.left).resolve_right fun l => out (l g.right)
  exact (not_lt.mpr (largest _ (mem_filter.mpr ⟨g.vertex,g.left,small⟩)))
    (card_lt_card ⟨sub,fun l => out (l g.right)⟩)

def toVertex (h : C.Contraction D) (V : D.Vertex) : C.Vertex := ⟨V.val,h V.property⟩

theorem Contraction.lift (h : C.Contraction D) (f : C.Fork S i j) :
    S ⊆ D.join i j :=
  f.le (h (D.fork f.ne).vertex) (D.fork f.ne).left (D.fork f.ne).right

theorem Contraction.equal (h : C.Contraction D) (f : C.Fork S i j) (v : S ∈ D.vertices) :
    D.join i j = S := Subset.antisymm ((D.fork f.ne).le v f.left f.right) (h.lift f)

theorem Contraction.merge (h : C.Contraction D) (V : C.Node) (z : V.val.val ∉ D.vertices)
    (f : C.Fork V.val.val i j) (g : C.Fork (C.parent V).val i k) :
    D.join i j = D.join i k := by
  have sub : V.val.val ⊂ D.join i j := ssubset_of_subset_of_ne (h.lift f)
    (fun e => z (e.symm ▸ (D.fork f.ne).vertex))
  have le := C.parent_le V (T:=toVertex h ⟨_,(D.fork f.ne).vertex⟩) sub
  exact Subset.antisymm ((D.fork f.ne).le (D.fork g.ne).vertex (D.fork g.ne).left
    (h.lift g ((C.parent_above V).1 f.right)))
    ((D.fork g.ne).le (D.fork f.ne).vertex (D.fork f.ne).left (le g.right))

end Tree

end LeanK6.Divisibility.Moduli
end
