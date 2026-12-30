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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Change

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v


open Set Topology Orbifold ChartMaps LeanK6.PeriodMaps.Atlas

namespace Switch
variable {A B X Y : Orbifold.Atlas}
variable {F : LocalMap X B} {G : LocalMap Y B} {P : A.Map X} {Q : A.Map Y}

def region (F : LocalMap X B) (G : LocalMap Y B) (P : A.Map X) (Q : A.Map Y)
    (i : X.Obj) (j : Y.Obj) : Set A.Obj :=
  P.base.obj ⁻¹' F.U i ∩ Q.base.obj ⁻¹' G.U j

structure Along (F : LocalMap X B) (G : LocalMap Y B) (P : A.Map X) (Q : A.Map Y) where
  app : ∀ {i : X.Obj} {j : Y.Obj} {x : A.Obj}
    (h : P.base.obj x ∈ F.U i) (k : Q.base.obj x ∈ G.U j),
    F.obj i ⟨_,h⟩ ⟶ G.obj j ⟨_,k⟩
  natural : ∀ {i l : X.Obj} {j m : Y.Obj} {x y : A.Obj}
    (h : P.base.obj x ∈ F.U i) (k : P.base.obj y ∈ F.U l)
    (r : Q.base.obj x ∈ G.U j) (s : Q.base.obj y ∈ G.U m) (a : x ⟶ y),
    F.arrow h k (P.base.map a) ≫ app k s = app h r ≫ G.arrow r s (Q.base.map a)
  continuous : ∀ i j, Continuous (fun t : ↥(region F G P Q i j) =>
    (⟨_,_,app (x:=t.val) t.property.1 t.property.2⟩ : Orbifold.Arrow B.Obj))

namespace Along
variable (η : Along F G P Q) {i l : X.Obj} {j m : Y.Obj} {x y : A.Obj}

def edge (h : P.base.obj x ∈ F.U i) (k : Q.base.obj x ∈ G.U j) : F.pt h ⟶ G.pt k :=
  B.jump (η.app h k)

theorem change (h : P.base.obj x ∈ F.U i) (k : P.base.obj y ∈ F.U l)
    (r : Q.base.obj x ∈ G.U j) (s : Q.base.obj y ∈ G.U m) (a : x ⟶ y) :
    F.change h k (P.base.map a) ≫ η.edge k s =
      η.edge h r ≫ G.change r s (Q.base.map a) := by
  unfold LocalMap.change edge
  rw [← B.jump_comp,← B.jump_comp,η.natural h k r s]

theorem move (h : P.base.obj x ∈ F.U i) (k : P.base.obj x ∈ F.U l)
    (r : Q.base.obj x ∈ G.U j) (s : Q.base.obj x ∈ G.U m) :
    F.change h k (𝟙 _) ≫ η.edge k s = η.edge h r ≫ G.change r s (𝟙 _) := by
  have e := η.change h k r s (𝟙 x)
  rw [P.base.map_id,Q.base.map_id] at e
  exact e

theorem square (p : Path x y) (h : x ∈ region F G P Q i j) (k : y ∈ region F G P Q i j)
    (m : range p ⊆ region F G P Q i j) :
    F.piece h.1 k.1 ≫ η.edge (x:=y) k.1 k.2 = η.edge (x:=x) h.1 h.2 ≫ G.piece h.2 k.2 := by
  let q : Path (⟨x,h⟩ : ↥(region F G P Q i j)) ⟨y,k⟩ :=
    ⟨⟨fun t => ⟨p t,m (mem_range_self t)⟩,p.continuous.subtype_mk _⟩,
      Subtype.ext p.source,Subtype.ext p.target⟩
  have hs : Continuous (fun t : ↥(region F G P Q i j) =>
      (⟨P.base.obj t.val,t.property.1⟩ : F.U i)) :=
    (P.objects.comp continuous_subtypeVal).subtype_mk _
  have ht : Continuous (fun t : ↥(region F G P Q i j) =>
      (⟨Q.base.obj t.val,t.property.2⟩ : G.U j)) :=
    (Q.objects.comp continuous_subtypeVal).subtype_mk _
  rw [F.piece_path _ _ (q.map hs),G.piece_path _ _ (q.map ht)]
  exact B.square (q.map (η.continuous i j))

def component (x : A.Obj) : F.atPoint (P.base.obj x) ⟶ G.atPoint (Q.base.obj x) :=
  η.edge (F.mem _) (G.mem _)

theorem step_square (p : Path x y) (h : x ∈ region F G P Q i j)
    (k : y ∈ region F G P Q i j) (m : range p ⊆ region F G P Q i j) :
    F.step h.1 k.1 ≫ η.component y = η.component x ≫ G.step h.2 k.2 := by
  unfold LocalMap.step component
  rw [Category.assoc,Category.assoc,η.move (x:=y) k.1 (F.mem _) k.2 (G.mem _),
    ← Category.assoc (F.piece _ _),η.square p h k m,Category.assoc (η.edge (x:=x) h.1 h.2),
    ← Category.assoc,η.move (x:=x) (F.mem _) h.1 (G.mem _) h.2,Category.assoc]

end Along
end Switch

end LeanK6.Divisibility.Algebraic.Fibered
end
