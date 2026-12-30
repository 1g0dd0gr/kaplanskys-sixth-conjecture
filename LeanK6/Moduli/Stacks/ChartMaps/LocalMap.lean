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

public import LeanK6.Moduli.Stacks.ChartMaps.Transport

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


structure LocalMap (A B : Orbifold.Atlas) where
  U : A.Obj → Set A.Obj
  mem : ∀ i, i ∈ U i
  op : ∀ i, IsOpen (U i)
  simple : ∀ i, SimplyConnectedSpace (U i)
  obj : ∀ i, C(U i,B.Obj)
  arrow : ∀ {i j x y : A.Obj}, ∀ h : x ∈ U i, ∀ k : y ∈ U j,
    (x ⟶ y) → (obj i ⟨x,h⟩ ⟶ obj j ⟨y,k⟩)
  unit : ∀ {i x : A.Obj} (h : x ∈ U i), arrow h h (𝟙 x) = 𝟙 _
  comp : ∀ {i j l x y z : A.Obj} (h : x ∈ U i) (k : y ∈ U j) (r : z ∈ U l)
    (f : x ⟶ y) (g : y ⟶ z), arrow h r (f ≫ g) = arrow h k f ≫ arrow k r g
  continuous : ∀ i j, Continuous (fun a : {p : Orbifold.Arrow A.Obj // p.src ∈ U i ∧ p.tgt ∈ U j} =>
    (⟨_,_,arrow a.property.1 a.property.2 a.val.hom⟩ : Orbifold.Arrow B.Obj))

namespace LocalMap
variable (F : LocalMap A B) {i j l x y z : A.Obj}

abbrev pt (h : x ∈ F.U i) := B.vertex (F.obj i ⟨x,h⟩)

def atPoint (x : A.Obj) := F.pt (F.mem x)

def change (h : x ∈ F.U i) (k : y ∈ F.U j) (f : x ⟶ y) : F.pt h ⟶ F.pt k :=
  B.jump (F.arrow h k f)

theorem change_id (h : x ∈ F.U i) : F.change h h (𝟙 x) = 𝟙 _ := by
  rw [change,F.unit,B.jump_id]

theorem change_comp (h : x ∈ F.U i) (k : y ∈ F.U j) (r : z ∈ F.U l)
    (f : x ⟶ y) (g : y ⟶ z) :
    F.change h k f ≫ F.change k r g = F.change h r (f ≫ g) := by
  rw [change,change,← B.jump_comp,← F.comp]
  rfl

def piece (h : x ∈ F.U i) (k : y ∈ F.U i) : F.pt h ⟶ F.pt k :=
  have := F.simple i
  B.segment ⟦(PathConnectedSpace.somePath (⟨x,h⟩ : F.U i) ⟨y,k⟩).map (F.obj i).continuous⟧

theorem piece_path (h : x ∈ F.U i) (k : y ∈ F.U i) (p : Path (⟨x,h⟩ : F.U i) ⟨y,k⟩) :
    F.piece h k = B.segment ⟦p.map (F.obj i).continuous⟧ := by
  have := F.simple i
  exact congrArg B.segment (_root_.Quotient.sound
    ((SimplyConnectedSpace.paths_homotopic _ p).map (F.obj i)))

theorem piece_comp (h : x ∈ F.U i) (k : y ∈ F.U i) (r : z ∈ F.U i) :
    F.piece h k ≫ F.piece k r = F.piece h r := by
  have := F.simple i
  let p := PathConnectedSpace.somePath (⟨x,h⟩ : F.U i) ⟨y,k⟩
  let q := PathConnectedSpace.somePath (⟨y,k⟩ : F.U i) ⟨z,r⟩
  rw [F.piece_path h k p,F.piece_path k r q,F.piece_path h r (p.trans q),
    Path.map_trans,← B.segment_trans]
  rfl

def step (h : x ∈ F.U i) (k : y ∈ F.U i) : F.atPoint x ⟶ F.atPoint y :=
  F.change (F.mem x) h (𝟙 _) ≫ F.piece h k ≫ F.change k (F.mem y) (𝟙 _)

theorem step_comp (h : x ∈ F.U i) (k : y ∈ F.U i) (r : z ∈ F.U i) :
    F.step h k ≫ F.step k r = F.step h r := by
  simp only [step,Category.assoc]
  rw [← Category.assoc (F.change k (F.mem y) _),F.change_comp,Category.id_comp,
    F.change_id,Category.id_comp,← Category.assoc (F.piece _ _),F.piece_comp]

end LocalMap

end LeanK6.Divisibility.ChartMaps
end

