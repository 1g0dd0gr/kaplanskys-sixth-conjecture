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

public import LeanK6.Moduli.MarkedSpheres.Children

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
variable {C D : Tree m}

structure Axis {C : Tree m} (V : C.Node) where
  i : Fin m
  j : Fin m
  k : Fin m
  below : C.Fork V.val.val i j
  above : C.Fork (C.parent V).val i k

def other (V : C.Node) : Fin m :=
  if first V.val = first (C.parent V) then second (C.parent V) else first (C.parent V)

theorem canonical_other (V : C.Node) : Canonical (C.parent V) (other V) := by
  unfold other
  split
  · exact canonical_second _
  exact canonical_first _

theorem upper_fork (V : C.Node) : C.Fork (C.parent V).val (first V.val) (other V) := by
  refine ⟨(C.parent V).property,(canonical_base V).1,(canonical_other V).1,?_⟩
  intro e
  have d := (canonical_base V).unique (canonical_other V) e
  rw [other] at d
  split at d
  · rename_i h
    exact (anchors (C.parent V)).ne (h.symm.trans d)
  · contradiction

def axis (V : C.Node) : Axis V :=
  ⟨_,_,_,anchors V.val,upper_fork V⟩

theorem Contraction.retained (h : C.Contraction D) (V : C.Node) (A : Axis V) :
    D.point (D.join A.i A.k) A.i = D.point (D.join A.i A.k) A.j ↔ V.val.val ∈ D.vertices := by
  constructor
  · intro same
    by_contra gone
    rw [← h.merge V gone A.below A.above] at same
    exact (D.fork A.below.ne).split same
  intro v
  have above := D.fork A.above.ne
  have le := Subset.trans (C.parent_above V).1 (h.lift A.above)
  exact D.constant v above.vertex
    ⟨le,fun l => (C.parent_above V).2 (Subset.trans (h.lift A.above) l)⟩ A.below.left A.below.right

variable [NeZero r]

def vicinity (C : Tree m) : Set (Stable m r) := {x | C.Contraction (reconstruct x)}

theorem mem_vicinity {x : Stable m r} :
    x ∈ C.vicinity ↔ ∀ i j, i ≠ j → ∀ k ∈ C.join i j, x.val i k j ≠ OnePoint.infty := by
  change C.Contraction (reconstruct x) ↔ _
  rw [contraction_iff]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun ne => ?_
  rw [← ((reconstruct x).fork ne).domain,reconstruct_coord]
  exact forall_congr' fun k => forall_congr' fun _ => mem_support.trans project_finite

theorem vicinity_open (C : Tree m) : IsOpen (C.vicinity (r:=r)) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  change ∀ᶠ y in 𝓝 x, y ∈ C.vicinity
  simp only [mem_vicinity,eventually_all]
  exact fun i j h k hk => (isOpen_ne_fun (coord_continuous i k j) continuous_const).mem_nhds
    (mem_vicinity.mp hx i j h k hk)

theorem vicinity_self {x : Stable m r} (h : project x = C.coord) : x ∈ C.vicinity := by
  change (reconstruct x).vertices ⊆ C.vertices
  rw [same_vertices ((reconstruct_coord x).trans h)]

end Tree

end LeanK6.Divisibility.Moduli
end
