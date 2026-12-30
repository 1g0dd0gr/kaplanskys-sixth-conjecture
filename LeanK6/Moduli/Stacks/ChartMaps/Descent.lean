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

public import LeanK6.Moduli.Stacks.ChartMaps.Squares
public import LeanK6.Moduli.Stacks.LocalCharts.Charted

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.ChartMaps
open CategoryTheory LeanK6.Divisibility.Orbifold LeanK6.PeriodMaps
open Set Filter Topology
open scoped Classical unitInterval CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A B R : Orbifold.Atlas}

open LeanK6.PeriodMaps.Atlas Presentations

namespace LocalMap
variable (F : LocalMap A B) {i j l x y z : A.Obj}

variable [LocallyPathConnectedSpace A.Obj]

theorem move (p : Path x y) (h : x ∈ F.U i) (k : y ∈ F.U i) (a : range p ⊆ F.U i) :
    F.steps.move ⟦p⟧ = F.step h k := F.steps.move_local p (i:=i) a

variable {u v : Orbifold.Arrow A.Obj}

def region (p : A.Obj × A.Obj) := F.domain p.1 p.2

theorem along (p : Path u v) :
    F.steps.move ⟦p.map A.source⟧ ≫ F.jump v.hom =
      F.jump u.hom ≫ F.steps.move ⟦p.map A.target⟧ := by
  refine PathClasses.path_induction F.region (fun i => F.op_domain i.1 i.2)
    (fun a => ⟨(a.src,a.tgt),F.mem a.src,F.mem a.tgt⟩)
    (fun {u v} q => F.steps.move ⟦q.map A.source⟧ ≫ F.jump v.hom =
      F.jump u.hom ≫ F.steps.move ⟦q.map A.target⟧) ?_ ?_ ?_ p
  · rintro u v q ⟨i,j⟩ H
    have h : u ∈ F.domain i j := H ⟨0,q.source⟩
    have k : v ∈ F.domain i j := H ⟨1,q.target⟩
    rw [F.move _ h.1 k.1 (by rintro _ ⟨t,rfl⟩; exact (H (mem_range_self t)).1),
        F.move _ h.2 k.2 (by rintro _ ⟨t,rfl⟩; exact (H (mem_range_self t)).2)]
    exact F.step_square q h k H
  · intro u v w p q h k
    rw [Path.map_trans,Path.map_trans]
    change F.steps.move (Path.Homotopic.Quotient.trans ⟦p.map A.source⟧ ⟦q.map A.source⟧) ≫
      F.jump w.hom = F.jump u.hom ≫
        F.steps.move (Path.Homotopic.Quotient.trans ⟦p.map A.target⟧ ⟦q.map A.target⟧)
    rw [F.steps.move_trans,F.steps.move_trans,Category.assoc,k,← Category.assoc,h,Category.assoc]
  · intro u v p q h k
    rw [← show (⟦p.map A.source⟧ : Path.Homotopic.Quotient _ _) = ⟦q.map A.source⟧ from
        _root_.Quotient.sound (h.map ⟨_,A.source⟩),
      ← show (⟦p.map A.target⟧ : Path.Homotopic.Quotient _ _) = ⟦q.map A.target⟧ from
        _root_.Quotient.sound (h.map ⟨_,A.target⟩)]
    exact k

def descent : A.Descent B.Orb where
  obj := F.atPoint
  segment := F.steps.move
  jump := F.jump
  segment_refl := F.steps.move_refl
  segment_trans := F.steps.move_trans
  jump_id _ := F.change_id _
  jump_comp f g := (F.change_comp _ _ _ f g).symm
  square := F.along

def induced : A.Orb ⥤ B.Orb := F.descent.functor

theorem map_jump (f : x ⟶ y) :
    F.induced.map (A.jump f) = F.jump f := F.descent.map_jump f

theorem charted : Charted F.induced := by
  rintro x y f ⟨u,rfl⟩
  exact ⟨F.arrow (F.mem _) (F.mem _) u,F.map_jump u⟩

theorem map_inside (p : Path x y) (h : x ∈ F.U i) (k : y ∈ F.U i) (a : range p ⊆ F.U i) :
    F.induced.map (A.segment ⟦p⟧) = F.step h k :=
  (F.descent.map_segment _).trans (F.move p h k a)

end LocalMap

end LeanK6.Divisibility.ChartMaps
end

