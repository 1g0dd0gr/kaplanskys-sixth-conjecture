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

public import LeanK6.Moduli.RootStacks.Ratios.LineAtlas

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Line
variable {A : Atlas}

structure Rule (A : Atlas) (m : ℕ) where
  coord : ∀ {S : Site}, A.Obj S → Index m → S.unop
  mark : ∀ {S : Site} (x : A.Obj S) i, coord x (.inl i) = 0
  pull : ∀ {S T : Site} (x : A.Obj S) (f : T ⟶ S) k,
    coord (x.pull f) k = f.unop.hom (coord x k)
  weight : ∀ {S : Site} {x y : A.Obj S}, (x ⟶ y) → Index m → S.unopˣ
  sections : ∀ {S : Site} {x y : A.Obj S} (p : x ⟶ y) k,
    (weight p k : S.unop) * coord y k = coord x k
  id : ∀ {S : Site} (x : A.Obj S) k, weight (𝟙 x) k = 1
  comp : ∀ {S : Site} {x y z : A.Obj S} (p : x ⟶ y) (q : y ⟶ z) k,
    weight (p ≫ q) k = weight p k * weight q k
  push : ∀ {S T : Site} (f : T ⟶ S) {x y : A.Obj S} (p : x ⟶ y) k,
    weight (A.map f p) k = Units.map f.unop.hom.toMonoidHom (weight p k)

namespace Rule
variable (F : Rule A m)

def localPoint (x : A.Obj S) : Point m S := point (F.coord x)

theorem localCoord (x : A.Obj S) (k : Index m) :
    Line.coord (F.localPoint x) k = F.coord x k := coord_point _ (F.mark x) _

def transport {x : A.Obj S} (g : T ⟶ S) {y : A.Obj T} (p : x.pull g ⟶ y) :
    (F.localPoint x).pull g ⟶ F.localPoint y := by
  refine Arrow.mk (F.weight p) ?_
  intro k
  rw [coord_pull,localCoord,localCoord,F.sections,F.pull]

theorem transport_scale {x : A.Obj S} (g : T ⟶ S) {y : A.Obj T} (p : x.pull g ⟶ y)
    (k : Index m) : scale (F.transport (x:=x) g p) k = F.weight p k := rfl

def obj (X : Section A S) : Bundle m S where
  domain := X.domain
  cover := X.cover
  obj f h := F.localPoint (X.obj f h)
  change f h g := F.transport (x:=X.obj f h) g (X.change f h g)
  self f h := by
    apply hom_ext
    intro k
    rw [transport_scale,X.self,F.id,scale_id]
  cocycle f h g l := by
    apply hom_ext
    intro k
    rw [scale_comp,scale_push,transport_scale,transport_scale,transport_scale,
      ← F.push,← F.comp,X.cocycle]

theorem section_coord (X : Section A S) (f : T ⟶ S) (h : X.domain f) (k : Index m) :
    Line.coord ((F.obj X).obj f h) k = F.coord (X.obj f h) k :=
  F.localCoord _ _

theorem section_change (X : Section A S) (f : T ⟶ S) (h : X.domain f)
    (g : U ⟶ T) (k : Index m) :
    scale ((F.obj X).change f h g) k = F.weight (X.change f h g) k := rfl

variable [A.Prestack] {X Y Z : Section A S}

def map (p : X ⟶ Y) : F.obj X ⟶ F.obj Y where
  app f hx hy := F.transport (x:=X.obj f hx) (𝟙 _) (p.app f hx hy)
  natural f hx hy g := by
    apply hom_ext
    intro k
    rw [scale_comp,scale_comp,scale_push,section_change,section_change,transport_scale,
      transport_scale,← F.push,← F.comp,← F.comp,p.natural]

theorem map_scale (p : X ⟶ Y) (f : T ⟶ S) (hx : X.domain f) (hy : Y.domain f)
    (k : Index m) : scale ((F.map p).app f hx hy) k = F.weight (p.app f hx hy) k := rfl

end Rule
end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
