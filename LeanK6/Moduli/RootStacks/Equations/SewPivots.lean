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

public import LeanK6.Moduli.RootStacks.Equations.SewPivot

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset
namespace Sew
variable {m t s n a r : ℕ}
variable {C C' : Tree t} {D D' : Tree s} {G : Tree n} {J : Join t s n a}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

open Grafted

variable (h : Grafted J C D G)
variable {A : Distance n}

theorem outer_pivot {B : Distance t} {V : C.Vertex}
    (f : G.Fork (h.outside V).val A.a A.b) (g : C.Fork V.val B.a B.b) :
    Pivot (outer J) C A B := by
  have o : ¬(A.a ∈ run n a s ∧ A.b ∈ run n a s) := fun w =>
    h.no_overlap V ⟨_,(D.fork (J.into_ne A.ne w.1 w.2)).vertex⟩
      (f.join_eq.symm.trans (h.inner_join A.ne w.1 w.2)).subset
  have e : C.join (J.out A.a) (J.out A.b) = V.val := by
    have t : outerSet J (C.join (J.out A.a) (J.out A.b)) = outerSet J V.val :=
      (h.outer_join A.ne o).symm.trans f.join_eq
    exact Subset.antisymm (outer_order.mp t.subset) (outer_order.mp t.symm.subset)
  have fork : C.Fork V.val (J.out A.a) (J.out A.b) := e ▸ C.fork (J.out_ne A.ne o)
  exact ⟨⟨trivial,trivial,J.out_ne A.ne o⟩,fun y => Distance.same_of_forks y fork g⟩

theorem inner_pivot {B : Distance s} {V : D.Vertex}
    (f : G.Fork (h.inside V).val A.a A.b) (g : D.Fork V.val B.a B.b) :
    Pivot (inner J) D A B := by
  have l := (mem_innerSet.mp f.left).1
  have r := (mem_innerSet.mp f.right).1
  have e : D.join (J.into A.a) (J.into A.b) = V.val := by
    have t : innerSet J (D.join (J.into A.a) (J.into A.b)) = innerSet J V.val :=
      (h.inner_join A.ne l r).symm.trans f.join_eq
    exact Subset.antisymm (inner_order.mp t.subset) (inner_order.mp t.symm.subset)
  have fork : D.Fork V.val (J.into A.a) (J.into A.b) := e ▸ D.fork (J.into_ne A.ne l r)
  exact ⟨⟨l,r,J.into_ne A.ne l r⟩,fun y => Distance.same_of_forks y fork g⟩

include h

variable (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)

theorem top_pivot : Pivot (outer J) C (G.marking hn none) (C.marking ht none) := by
  refine outer_pivot h (V:=C.top ht) ?_ (anchors _)
  rw [← h.top_eq ht hn]
  exact anchors _

theorem outer_mark (i : Fin n) (hi : i ∉ run n a s) :
    Pivot (outer J) C (G.marking hn (some i)) (C.marking ht (some (J.out i))) := by
  refine outer_pivot h (V:=C.leaf ht (J.out i)) ?_ (anchors _)
  rw [← h.outside_leaf ht hn hi]
  exact anchors _

theorem inner_mark (i : Fin n) (hi : i ∈ run n a s) :
    Pivot (inner J) D (G.marking hn (some i)) (D.marking hs (some (J.into i))) := by
  refine inner_pivot h (V:=D.leaf hs (J.into i)) ?_ (anchors _)
  rw [← h.inside_leaf hs hn hi]
  exact anchors _

theorem outer_low (V : C.Node) :
    Pivot (outer J) C (axis (h.outNode V)).low (axis V).low :=
  outer_pivot h (V:=V.val) (axis (h.outNode V)).below (axis V).below

theorem outer_high (V : C.Node) :
    Pivot (outer J) C (axis (h.outNode V)).high (axis V).high := by
  refine outer_pivot h (V:=C.parent V) ?_ (axis _).above
  rw [← h.outside_parent]
  exact (axis _).above

theorem inner_low (V : D.Node) :
    Pivot (inner J) D (axis (h.inNode ht V.val)).low (axis V).low :=
  inner_pivot h (V:=V.val) (axis (h.inNode ht V.val)).below (axis V).below

theorem inner_high (V : D.Node) :
    Pivot (inner J) D (axis (h.inNode ht V.val)).high (axis V).high := by
  refine inner_pivot h (V:=D.parent V) ?_ (axis _).above
  rw [← h.inside_parent ht]
  exact (axis _).above

theorem seam_low :
    Pivot (inner J) D (axis (h.inNode ht (D.top hs))).low (D.marking hs none) :=
  inner_pivot h (V:=D.top hs) (axis (h.inNode ht (D.top hs))).below (anchors (D.top hs))

theorem seam_high :
    Pivot (outer J) C (axis (h.inNode ht (D.top hs))).high (C.marking ht (some ⟨a,J.mark⟩)) := by
  refine outer_pivot h (V:=C.leaf ht ⟨a,J.mark⟩) ?_ (anchors _)
  rw [← h.seam_parent ht hs]
  exact (axis _).above

end Sew

end LeanK6.Divisibility.RootAlgebra
end
