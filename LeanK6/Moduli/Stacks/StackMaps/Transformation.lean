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

public import LeanK6.Moduli.Stacks.ChartMaps.Descent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.ChartMaps.LocalMap
open Set Filter Topology
open scoped ContDiff
open CategoryTheory Orbifold LeanK6.PeriodMaps.Atlas

variable {A B : Orbifold.Atlas} {F G : LocalMap A B}

structure Transformation (F G : LocalMap A B) where
  app : ∀ {i j x : A.Obj} (h : x ∈ F.U i) (k : x ∈ G.U j),
    F.obj i ⟨x,h⟩ ⟶ G.obj j ⟨x,k⟩
  natural : ∀ {i j l m x y : A.Obj} (h : x ∈ F.U i) (k : y ∈ F.U j)
    (r : x ∈ G.U l) (s : y ∈ G.U m) (a : x ⟶ y),
    F.arrow h k a ≫ app k s = app h r ≫ G.arrow r s a
  continuous : ∀ i j, Continuous (fun t : ↥(F.U i ∩ G.U j) =>
    (⟨_,_,app t.property.1 t.property.2⟩ : Orbifold.Arrow B.Obj))

namespace Transformation

variable (η : Transformation F G) {i j l m x y : A.Obj}

def edge (h : x ∈ F.U i) (k : x ∈ G.U j) : F.pt h ⟶ G.pt k :=
  B.jump (η.app h k)

theorem change (h : x ∈ F.U i) (k : y ∈ F.U j)
    (r : x ∈ G.U l) (s : y ∈ G.U m) (a : x ⟶ y) :
    F.change h k a ≫ η.edge k s = η.edge h r ≫ G.change r s a := by
  unfold LocalMap.change edge
  rw [← B.jump_comp,← B.jump_comp,η.natural h k r s]

theorem square (p : Path x y) (h : x ∈ F.U i ∩ G.U j) (k : y ∈ F.U i ∩ G.U j)
    (m : range p ⊆ F.U i ∩ G.U j) :
    F.piece h.1 k.1 ≫ η.edge k.1 k.2 = η.edge h.1 h.2 ≫ G.piece h.2 k.2 := by
  let q : Path (⟨x,h⟩ : ↥(F.U i ∩ G.U j)) ⟨y,k⟩ :=
    ⟨⟨fun t => ⟨p t,m (mem_range_self t)⟩,p.continuous.subtype_mk _⟩,
      Subtype.ext p.source,Subtype.ext p.target⟩
  have hs : Continuous (fun t : ↥(F.U i ∩ G.U j) => (⟨t.val,t.property.1⟩ : F.U i)) :=
    continuous_subtypeVal.subtype_mk _
  have ht : Continuous (fun t : ↥(F.U i ∩ G.U j) => (⟨t.val,t.property.2⟩ : G.U j)) :=
    continuous_subtypeVal.subtype_mk _
  rw [F.piece_path _ _ (q.map hs),G.piece_path _ _ (q.map ht)]
  exact B.square (q.map (η.continuous i j))

def component (x : A.Obj) : F.atPoint x ⟶ G.atPoint x :=
  η.edge (F.mem x) (G.mem x)

theorem step_square (p : Path x y) (h : x ∈ F.U i ∩ G.U j) (k : y ∈ F.U i ∩ G.U j)
    (m : range p ⊆ F.U i ∩ G.U j) :
    F.step h.1 k.1 ≫ η.component y = η.component x ≫ G.step h.2 k.2 := by
  unfold step component
  rw [Category.assoc,Category.assoc,η.change k.1 (F.mem y) k.2 (G.mem y),
    ← Category.assoc (F.piece _ _),η.square p h k m,Category.assoc (η.edge h.1 h.2),
    ← Category.assoc,η.change (F.mem x) h.1 (G.mem x) h.2,Category.assoc]

variable [LocallyPathConnectedSpace A.Obj]

theorem along (p : Path x y) :
    F.steps.move ⟦p⟧ ≫ η.component y = η.component x ≫ G.steps.move ⟦p⟧ := by
  refine PathClasses.path_induction (fun i => F.U i ∩ G.U i)
    (fun i => (F.op i).inter (G.op i)) (fun x => ⟨x,F.mem x,G.mem x⟩)
    (fun {x y} q => F.steps.move ⟦q⟧ ≫ η.component y = η.component x ≫ G.steps.move ⟦q⟧)
    ?_ ?_ ?_ p
  · intro x y q i H
    have h : x ∈ F.U i ∩ G.U i := H ⟨0,q.source⟩
    have k : y ∈ F.U i ∩ G.U i := H ⟨1,q.target⟩
    rw [F.move q h.1 k.1 (H.trans inter_subset_left),
      G.move q h.2 k.2 (H.trans inter_subset_right)]
    exact η.step_square q h k H
  · intro x y z p q h k
    change F.steps.move (Path.Homotopic.Quotient.trans ⟦p⟧ ⟦q⟧) ≫ η.component z =
      η.component x ≫ G.steps.move (Path.Homotopic.Quotient.trans ⟦p⟧ ⟦q⟧)
    rw [F.steps.move_trans,G.steps.move_trans,Category.assoc,k,← Category.assoc,h,Category.assoc]
  · intro x y p q h k
    rw [← show (⟦p⟧ : Path.Homotopic.Quotient _ _) = ⟦q⟧ from _root_.Quotient.sound h]
    exact k

def induced : F.induced ⟶ G.induced where
  app x := η.component (A.point x)
  naturality X Y f := by
    refine A.naturality (F:=F.induced) (G:=G.induced)
      (fun x => η.component (A.point x)) ?_ ?_ f
    · intro x y p
      obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      unfold LocalMap.induced
      rw [F.descent.map_segment,G.descent.map_segment]
      exact η.along p
    · intro x y a
      rw [F.map_jump,G.map_jump]
      exact η.change (F.mem x) (F.mem y) (G.mem x) (G.mem y) a

theorem induced_app (x : A.Obj) :
    η.induced.app (A.vertex x) = B.jump (η.app (F.mem x) (G.mem x)) := rfl

end Transformation

end LeanK6.Divisibility.ChartMaps.LocalMap
end
