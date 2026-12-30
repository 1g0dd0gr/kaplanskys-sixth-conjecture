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

public import LeanK6.Moduli.NormalizedBoundary.LineEquations
public import LeanK6.Moduli.NormalizedBoundary.Groupoid

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

open RootAlgebra.Ratios

structure LineObject (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) where
  obj : Line.Roots m r S
  components : Components (Cut m) S.unop
  equation : LineSections obj components

namespace LineObject

structure Hom (X Y : LineObject m r S) where
  map : X.obj ⟶ Y.obj
  agree : X.components = Y.components

@[ext] theorem Hom.ext {X Y : LineObject m r S} {f g : Hom X Y} (h : f.map = g.map) : f = g := by
  cases f
  cases g
  congr

def iso {X Y : Line.Roots m r S} (u : X ⟶ Y) : X ≅ Y :=
  Comma.isoMk (asIso u.left) (asIso u.right) u.w

instance groupoid : Groupoid (LineObject m r S) where
  Hom := Hom
  id X := ⟨𝟙 X.obj,rfl⟩
  comp u v := ⟨u.map ≫ v.map,u.agree.trans v.agree⟩
  inv u := ⟨(iso u.map).inv,u.agree.symm⟩
  id_comp u := Hom.ext (Category.id_comp u.map)
  comp_id u := Hom.ext (Category.comp_id u.map)
  assoc u v w := Hom.ext (Category.assoc u.map v.map w.map)
  inv_comp u := Hom.ext (iso u.map).inv_hom_id
  comp_inv u := Hom.ext (iso u.map).hom_inv_id

def pull (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (f : T ⟶ S) :
    LineObject m r S ⥤ LineObject m r T where
  obj X := ⟨(Line.restrictRoots m r f).obj X.obj,X.components.pull f,line_restrict f X.equation⟩
  map u := ⟨(Line.restrictRoots m r f).map u.map,congrArg (·.pull f) u.agree⟩
  map_id X := Hom.ext ((Line.restrictRoots m r f).map_id X.obj)
  map_comp u v := Hom.ext ((Line.restrictRoots m r f).map_comp u.map v.map)

end LineObject

def classify (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) : Object m r S ⥤ LineObject m r S where
  obj X := ⟨(Line.classifyAt m r S).obj X.obj,X.components,
    (line_sections _ _).mp X.equation⟩
  map u := ⟨(Line.classifyAt m r S).map u.map,u.agree⟩
  map_id X := LineObject.Hom.ext ((Line.classifyAt m r S).map_id X.obj)
  map_comp u v := LineObject.Hom.ext ((Line.classifyAt m r S).map_comp u.map v.map)

def classify_full : (classify m r S).FullyFaithful := by
  let : (Line.classifyAt m r S).IsEquivalence := Line.classifies (.mk (op S))
  let F := Functor.FullyFaithful.ofFullyFaithful (Line.classifyAt m r S)
  exact {
    preimage u := ⟨F.preimage u.map,u.agree⟩
    map_preimage u := LineObject.Hom.ext (F.map_preimage u.map)
    preimage_map u := Object.Hom.ext (F.preimage_map u.map) }

theorem classify_onto (Y : LineObject m r S) :
    ∃ X : Object m r S, Nonempty ((classify m r S).obj X ⟶ Y) := by
  let : (Line.classifyAt m r S).IsEquivalence := Line.classifies (.mk (op S))
  let W := (Line.classifyAt m r S).objPreimage Y.obj
  let e := (Line.classifyAt m r S).objObjPreimageIso Y.obj
  have h : Equations W Y.components :=
    (Weighted.classify_iff W _).mp
      (Weighted.stable e.inv.right ((line_iff_weighted Y.obj _).mp Y.equation))
  exact ⟨⟨W,Y.components,h⟩,⟨⟨e.hom,rfl⟩⟩⟩

instance classify_equivalence : (classify m r S).IsEquivalence where
  faithful := classify_full.faithful
  full := classify_full.full
  essSurj := ⟨fun Y => by
    obtain ⟨X,⟨u⟩⟩ := classify_onto Y
    exact ⟨X,⟨asIso u⟩⟩⟩

def lineComparison (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) :
    Object m r S ≌ LineObject m r S := (classify m r S).asEquivalence

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
