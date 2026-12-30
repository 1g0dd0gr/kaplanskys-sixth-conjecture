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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchProjection
public import LeanK6.Moduli.Stacks.StackMaps.Transformation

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

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open ChartMaps Set Orbifold LeanK6.PeriodMaps.Atlas

variable {A B C : Orbifold.Atlas} {F : LocalMap A B} {P : Orbifold.Atlas.Map B C}
  {G : Orbifold.Atlas.Map A C}

structure Comparison (F : LocalMap A B) (P : Orbifold.Atlas.Map B C)
    (G : Orbifold.Atlas.Map A C) where
  app : ∀ {i x : A.Obj} (h : x ∈ F.U i), P.base.obj (F.obj i ⟨x,h⟩) ⟶ G.base.obj x
  natural : ∀ {i j x y : A.Obj} (h : x ∈ F.U i) (k : y ∈ F.U j) (f : x ⟶ y),
    P.base.map (F.arrow h k f) ≫ app k = app h ≫ G.base.map f
  continuous : ∀ i, Continuous (fun x : F.U i => (⟨_,_,app x.property⟩ : Orbifold.Arrow C.Obj))

namespace Comparison

variable (e : Comparison F P G) {i j x y : A.Obj}

def edge (h : x ∈ F.U i) : P.induced.obj (F.pt h) ⟶ G.induced.obj (A.vertex x) :=
  C.jump (e.app h)

theorem change (h : x ∈ F.U i) (k : y ∈ F.U j) (f : x ⟶ y) :
    P.induced.map (F.change h k f) ≫ e.edge k = e.edge h ≫ G.induced.map (A.jump f) := by
  unfold LocalMap.change edge
  rw [P.map_jump,G.map_jump,← C.jump_comp,← C.jump_comp,e.natural h k]

theorem change_id (h : x ∈ F.U i) (k : x ∈ F.U j) :
    P.induced.map (F.change h k (𝟙 x)) ≫ e.edge k = e.edge h := by
  rw [e.change,A.jump_id,G.induced.map_id,Category.comp_id]

theorem piece (p : Path x y) (h : x ∈ F.U i) (k : y ∈ F.U i)
    (m : range p ⊆ F.U i) :
    P.induced.map (F.piece h k) ≫ e.edge k =
      e.edge h ≫ G.induced.map (A.segment ⟦p⟧) := by
  let q : Path (⟨x,h⟩ : F.U i) ⟨y,k⟩ :=
    ⟨⟨fun t => ⟨p t,m (mem_range_self t)⟩,p.continuous.subtype_mk _⟩,
      Subtype.ext p.source,Subtype.ext p.target⟩
  rw [F.piece_path _ _ q,P.map_segment,G.map_segment]
  exact C.square (q.map (e.continuous i))

def component (x : A.Obj) : P.induced.obj (F.atPoint x) ⟶ G.induced.obj (A.vertex x) :=
  e.edge (F.mem x)

theorem step (p : Path x y) (h : x ∈ F.U i) (k : y ∈ F.U i) (m : range p ⊆ F.U i) :
    P.induced.map (F.step h k) ≫ e.component y =
      e.component x ≫ G.induced.map (A.segment ⟦p⟧) := by
  unfold LocalMap.step component
  rw [P.induced.map_comp,P.induced.map_comp,Category.assoc,Category.assoc,e.change_id,
    e.piece p h k m,← Category.assoc,e.change_id]

variable [LocallyPathConnectedSpace A.Obj]

theorem along (p : Path x y) :
    P.induced.map (F.steps.move ⟦p⟧) ≫ e.component y =
      e.component x ≫ G.induced.map (A.segment ⟦p⟧) := by
  refine PathClasses.path_induction F.U F.op (fun x => ⟨x,F.mem x⟩)
    (fun {x y} q => P.induced.map (F.steps.move ⟦q⟧) ≫ e.component y =
      e.component x ≫ G.induced.map (A.segment ⟦q⟧)) ?_ ?_ ?_ p
  · intro x y q i H
    have h : x ∈ F.U i := H ⟨0,q.source⟩
    have k : y ∈ F.U i := H ⟨1,q.target⟩
    rw [F.move q h k H]
    exact e.step q h k H
  · intro x y z p q h k
    change P.induced.map (F.steps.move (Path.Homotopic.Quotient.trans ⟦p⟧ ⟦q⟧)) ≫
      e.component z = e.component x ≫ G.induced.map
        (A.segment (Path.Homotopic.Quotient.trans ⟦p⟧ ⟦q⟧))
    rw [F.steps.move_trans,A.segment_trans,P.induced.map_comp,G.induced.map_comp,
      Category.assoc,k,← Category.assoc,h,Category.assoc]
  · intro x y p q h k
    rw [← show (⟦p⟧ : Path.Homotopic.Quotient _ _) = ⟦q⟧ from _root_.Quotient.sound h]
    exact k

def induced : F.induced ⋙ P.induced ≅ G.induced :=
  NatIso.ofComponents (fun x => asIso (e.component (A.point x))) (by
    intro X Y f
    refine A.naturality (F:=F.induced ⋙ P.induced) (G:=G.induced)
      (fun x => e.component (A.point x)) ?_ ?_ f
    · intro x y p
      obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      rw [CategoryTheory.Functor.comp_map]
      unfold LocalMap.induced
      rw [F.descent.map_segment]
      exact e.along p
    · intro x y a
      rw [CategoryTheory.Functor.comp_map,F.map_jump]
      exact e.change (F.mem x) (F.mem y) a)

theorem induced_app (x : A.Obj) :
    e.induced.hom.app (A.vertex x) = C.jump (e.app (F.mem x)) := rfl

end Comparison

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
