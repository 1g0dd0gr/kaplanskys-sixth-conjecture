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
public import LeanK6.Moduli.RootStacks.Transfer.Compare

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


variable {X Y T : Type} [Groupoid.{0} X] [Groupoid.{0} Y] [Groupoid.{0} T]
    (u₀ : A.Orb ⥤ X) (w : Z.Orb ≌ Y) (j : D.Orb ≌ T)
    (G : X × T ⥤ Y) (α : family f ⋙ w.functor ⟶ (u₀.prod j.functor) ⋙ G)

local notation "p₀" => CategoryTheory.Functor.comp (π₀) u₀

variable {d e : T} (γ : d ⟶ e)

include α

theorem on_parameter (x : A.Orb) {a b : D.Orb} (p : a ⟶ b) :
    w.functor.map ((Stack.trajectory (F) p).app x) ≫ α.app (x,b) =
      α.app (x,a) ≫ G.map (𝟙 (u₀.obj x) ×ₘ j.functor.map p) := by
  have h := α.naturality (𝟙 x ×ₘ p)
  change w.functor.map ((family f).map (𝟙 x ×ₘ p)) ≫ α.app (x,b) =
    α.app (x,a) ≫ G.map (u₀.map (𝟙 x) ×ₘ j.functor.map p) at h
  rw [on_factor,u₀.map_id] at h
  exact h

theorem close (x : A.Orb) :
    w.functor.map ((Stack.trajectory (F) (j.inverse.map γ)).app x) ≫
        α.app (x,j.inverse.obj e) ≫ G.map (𝟙 (u₀.obj x) ×ₘ j.counitIso.hom.app e) =
      (α.app (x,j.inverse.obj d) ≫ G.map (𝟙 (u₀.obj x) ×ₘ j.counitIso.hom.app d)) ≫
        G.map (𝟙 (u₀.obj x) ×ₘ γ) := by
  rw [← Category.assoc,on_parameter,Category.assoc,Category.assoc]
  let H := CategoryTheory.Prod.sectR (u₀.obj x) T ⋙ G
  have t := j.counitIso.hom.naturality γ
  have q := (H.map_comp _ _).symm.trans ((congrArg H.map t).trans (H.map_comp _ _))
  exact congrArg (α.app (x,j.inverse.obj d) ≫ ·) q

theorem axis (E : LocalSystem Y) (s : E.Semisimple) (a : E.H) :
    Equation (A.stack.dm.normal i) E a
      (Functor.whiskerLeft (p₀) (alongPath G γ)) := by
  have t : (E.pull w.functor).Semisimple := fun x =>
    (s _).onto (f:=w.functor.mapVertexGroup x) (fun g => w.functor.map_surjective g)
  have k := post w.functor E a
    (all_paths f i (E.pull w.functor) t (E.pullH w.functor a) (j.inverse.map γ))
  refine k.square (sliceIso f i u₀ w j G α d) (sliceIso f i u₀ w j G α e) ?_
  exact fun x => close f u₀ w j G α γ ((π₀).obj x)

end LeanK6.Divisibility.RootTransfer
end
