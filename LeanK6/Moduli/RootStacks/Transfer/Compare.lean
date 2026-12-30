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
public import LeanK6.Moduli.RootStacks.Transfer.Paths

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 9500
set_option synthInstance.maxHeartbeats 135000

namespace LeanK6.Divisibility.RootTransfer
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal


open CategoryTheory Orbifold Uniformization
open scoped CategoryTheory.Prod
open Algebraic Algebraic.Fibered
universe u v
variable {A D Z : PositiveFormStack.{u,v}} (f : A.Map D Z) (i : A.I)

local notation "F" => PositiveFormStack.asMap f
local notation "π₀" => SmoothProperMetricStack.includePart (Stack.dm (PositiveFormStack.stack A)) i


abbrev family : A.Orb × D.Orb ⥤ Z.Orb :=
  Functor.uncurry.obj (Stack.present (F)).family.flip

theorem on_source {x y : A.Orb} (p : x ⟶ y) (d : D.Orb) :
    (family f).map (p ×ₘ 𝟙 d) = (Stack.slice (F) d).map p := by
  change (Stack.slice (F) d).map p ≫ ((Stack.present (F)).family.map (𝟙 d)).app y = _
  rw [(Stack.present (F)).family.map_id,NatTrans.id_app]
  exact Category.comp_id ((Stack.slice (F) d).map p)

theorem on_factor (x : A.Orb) {d e : D.Orb} (p : d ⟶ e) :
    (family f).map (𝟙 x ×ₘ p) = (Stack.trajectory (F) p).app x := by
  change (Stack.slice (F) d).map (𝟙 x) ≫ (Stack.trajectory (F) p).app x = _
  rw [(Stack.slice (F) d).map_id,Category.id_comp]

variable {X Y T : Type} [Groupoid.{0} X] [Groupoid.{0} Y] [Groupoid.{0} T]
    (u₀ : A.Orb ⥤ X) (w : Z.Orb ≌ Y) (j : D.Orb ≌ T)
    (G : X × T ⥤ Y) (α : family f ⋙ w.functor ⟶ (u₀.prod j.functor) ⋙ G)

local notation "p₀" => CategoryTheory.Functor.comp (π₀) u₀


def endpoint (z : D.Orb) : Stack.slice (F) z ⋙ w.functor ⟶ u₀ ⋙ atPoint G (j.functor.obj z) where
  app x := α.app (x,z)
  naturality {x y} q := by
    have h := α.naturality (q ×ₘ 𝟙 z)
    change w.functor.map ((family f).map (q ×ₘ 𝟙 z)) ≫ α.app (y,z) =
      α.app (x,z) ≫ G.map (u₀.map q ×ₘ j.functor.map (𝟙 z)) at h
    rw [on_source,j.functor.map_id] at h
    exact h

def sliceIso (d : T) :
    ((π₀) ⋙ Stack.slice (F) (j.inverse.obj d)) ⋙ w.functor ⟶
    (p₀) ⋙ atPoint G d :=
  Functor.whiskerLeft (π₀) (endpoint f u₀ w j G α (j.inverse.obj d) ≫
    Functor.whiskerLeft u₀ (alongPath G (j.counitIso.hom.app d)))

end LeanK6.Divisibility.RootTransfer
end
