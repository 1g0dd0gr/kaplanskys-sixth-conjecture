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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleEmbedding

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Bundled
variable {m r : ℕ}

variable [Fact (2 ≤ m)] [NeZero r] {x y : Local m r S}

def edge (p : x ⟶ y) : (Bundle.Pair r (x.index,y.index)).Pt S.unop :=
  (arrowPoints (tree x.index) (tree y.index) r S.unop).symm ⟨read x,read y,p⟩

theorem edge_apply (p : x ⟶ y) :
    arrowPoints (tree x.index) (tree y.index) r S.unop (edge p) = ⟨read x,read y,p⟩ :=
  (arrowPoints _ _ _ _).apply_symm_apply _

def send (p : x ⟶ y) : (Bundle.arrows m r).Pt S.unop :=
  (Bundle.arrowIn r x.index y.index).app (edge p)

theorem start (p : x ⟶ y) : (Bundle.source m r).app (send p) = embed x := by
  rw [send,Bundle.source_in,embed]
  congr 1
  apply (RootAlgebra.chartPoints _ _ _).injective
  rw [source_points,edge_apply,chart_point]

theorem stop (p : x ⟶ y) : (Bundle.target m r).app (send p) = embed y := by
  rw [send,Bundle.target_in,embed]
  congr 1
  apply (RootAlgebra.chartPoints _ _ _).injective
  rw [target_points,edge_apply,chart_point]

theorem send_injective : Function.Injective (send (x:=x) (y:=y)) := by
  intro p q h
  have e : edge p = edge q := Gather.inc_injective (Bundle.Pair r) _ h
  have g := congrArg (arrowPoints (tree x.index) (tree y.index) r S.unop) e
  rw [edge_apply,edge_apply] at g
  exact mk_inj g

theorem send_pull (p : x ⟶ y) (f : T ⟶ S) :
    send ((roots m r).map f p) = Affine.push f.unop.hom (send p) := by
  rw [send,send,Regular.push_app]
  apply congrArg ((Bundle.arrowIn r x.index y.index).app)
  apply (arrowPoints _ _ _ _).injective
  rw [arrow_natural,edge_apply]
  exact congrArg (ArrowPoint.push f.unop.hom) (edge_apply p).symm

def chartObj (i : TreeIndex m) (x : Slice (tree i) r S.unop) : Local m r S :=
  coordinate i ((RootAlgebra.chartPoints _ _ _).symm x)

omit [Fact (2 ≤ m)] [NeZero r] in
theorem chartObj_read (i : TreeIndex m) (x : Slice (tree i) r S.unop) :
    read (chartObj (S:=S) i x) = x :=
  (read_coordinate _ _).trans ((RootAlgebra.chartPoints _ _ _).apply_symm_apply x)

omit [NeZero r] in
theorem realizePoint (w : ArrowPoint (tree x.index) (tree y.index) r S.unop)
    (hx : read x = w.source) (hy : read y = w.target) : ∃ p : x ⟶ y,
    ArrowPoint.mk (read x) (read y) p = w := by
  rcases w with ⟨s,t,a⟩
  change read x = s at hx
  change read y = t at hy
  subst s t
  exact ⟨a,rfl⟩

theorem realizeEdge (i j : TreeIndex m) (a : (Bundle.Pair r (i,j)).Pt S.unop) :
    ∃ x y : Local m r S, ∃ p : x ⟶ y, send p = (Bundle.arrowIn r i j).app a := by
  let w := arrowPoints (tree i) (tree j) r S.unop a
  let x := chartObj (S:=S) i w.source
  let y := chartObj (S:=S) j w.target
  obtain ⟨p,hp⟩ := realizePoint (x:=x) (y:=y) w
    (chartObj_read (S:=S) i w.source) (chartObj_read (S:=S) j w.target)
  refine ⟨x,y,p,?_⟩
  apply congrArg ((Bundle.arrowIn r i j).app)
  apply (arrowPoints (tree i) (tree j) r S.unop).injective
  exact (edge_apply p).trans hp

end Bundled

end LeanK6.Divisibility.RootComparison.Etale
end
