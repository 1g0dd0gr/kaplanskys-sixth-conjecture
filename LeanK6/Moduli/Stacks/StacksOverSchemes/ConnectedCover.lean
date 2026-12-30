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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.Connected
public import LeanK6.Moduli.Stacks.StacksOverSchemes.Geometry

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory Topology Filter
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

variable {A D : Presentation} {X Y Z : Space.{u,v}}

theorem PairMap.connected_cover (f : PairMap X Y Z) (a : Chart A X) (b : Chart D Y)
    (G : Geometry Z) (na : Nonempty A.Obj) (nd : Nonempty D.Obj)
    (ca : ∀ x y : A.Obj, Nonempty (A.atlas.vertex x ⟶ A.atlas.vertex y))
    (cd : ∀ x y : D.Obj, Nonempty (D.atlas.vertex x ⟶ D.atlas.vertex y)) :
    ∃ i, Nonempty (Cover (G.chart i).a (f.pair a.atlas b.atlas) (A.dim + D.dim)) := by
  obtain ⟨V,v⟩ := G.covers.lifts (A.objects.prod D.objects) (f.pair a.atlas b.atlas)
  obtain ⟨i,h⟩ := connected_surjective (A := A) (D := D)
    (fun i => (G.chart i).a) (f.pair a.atlas b.atlas)
    V.p V.z V.smooth V.etale v V.cover G.disjoint
    (fun g h => ⟨(f.map ℂ).map (a.decode g rfl rfl ×ₘ b.decode h rfl rfl)⟩)
    na nd ca cd
  exact ⟨i,⟨⟨V.W i,V.smooth i,V.p i,V.etale i,h,V.z i,(v i).some⟩⟩⟩

end LeanK6.Divisibility.Algebraic.Fibered
end

