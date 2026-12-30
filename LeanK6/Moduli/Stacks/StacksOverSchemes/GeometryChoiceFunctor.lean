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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.GeometryChoiceIndex
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Choice

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
set_option synthInstance.maxSize 7000

universe u v
open Topology Set Filter Orbifold.Coproduct

variable {X : Space.{u,v}}

namespace Geometry

variable (G H : Geometry X)

def component (x : G.dm.Orb) : G.I := (G.dm.atlas.point x).1

def objectAt (x : G.dm.Orb) : X.fiber ℂ :=
  (G.chart (G.component x)).a.obj
    ((G.chart (G.component x)).presentation.point (G.dm.atlas.point x).2)

def partEquivalence (i : G.I) :
    (G.dm.charts i).Orb ≌ (H.dm.charts (G.tag H i)).Orb :=
  Choice.equivalence (G.chart i).chart (H.chart (G.tag H i)).chart
    (G.coverTo H i) (G.coverFrom H i)

def change : G.dm.Orb ⥤ H.dm.Orb :=
  combine G.dm.charts (fun i => (G.partEquivalence H i).functor ⋙ embed H.dm.charts (G.tag H i))

theorem change_part (i : G.I) :
    embed G.dm.charts i ⋙ G.change H =
      (G.partEquivalence H i).functor ⋙ embed H.dm.charts (G.tag H i) :=
  embed_combine _ _ _

theorem change_arrow {i : G.I} {x y : (G.dm.charts i).Orb} (f : x ⟶ y) :
    (G.change H).map ((embed G.dm.charts i).map f) =
      (embed H.dm.charts (G.tag H i)).map ((G.partEquivalence H i).functor.map f) :=
  congrArg (CategoryTheory.Sigma.desc
    (fun i => (G.partEquivalence H i).functor ⋙ embed H.dm.charts (G.tag H i))).map
      (split_embed G.dm.charts f)

instance change_full : (G.change H).Full where
  map_surjective := by
    intro x y p
    obtain ⟨i,x,rfl⟩ := all_objects G.dm.charts x
    obtain ⟨j,y,rfl⟩ := all_objects G.dm.charts y
    have eq : G.tag H i = G.tag H j :=
      same_index H.dm.charts (x:=(G.partEquivalence H i).functor.obj x)
        (y:=(G.partEquivalence H j).functor.obj y) p
    obtain rfl : i = j := (G.indexEquiv H).injective eq
    let E := G.partEquivalence H i
    let q : E.functor.obj x ⟶ E.functor.obj y := (embed H.dm.charts (G.tag H i)).preimage p
    refine ⟨(embed G.dm.charts i).map (E.functor.preimage q),?_⟩
    rw [G.change_arrow,(G.partEquivalence H i).functor.map_preimage]
    exact (embed H.dm.charts (G.tag H i)).map_preimage p

instance change_faithful : (G.change H).Faithful where
  map_injective := by
    intro x y p q h
    obtain ⟨i,x,rfl⟩ := all_objects G.dm.charts x
    obtain ⟨j,y,rfl⟩ := all_objects G.dm.charts y
    obtain rfl : i = j := same_index G.dm.charts p
    obtain ⟨p,rfl⟩ := (embed G.dm.charts i).map_surjective p
    obtain ⟨q,rfl⟩ := (embed G.dm.charts i).map_surjective q
    rw [G.change_arrow,G.change_arrow] at h
    exact congrArg (embed G.dm.charts i).map ((G.partEquivalence H i).functor.map_injective
      ((embed H.dm.charts (G.tag H i)).map_injective h))

end Geometry
end LeanK6.Divisibility.Algebraic.Fibered
end
