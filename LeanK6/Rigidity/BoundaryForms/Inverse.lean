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

public import LeanK6.Rigidity.BoundaryForms.Restriction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms

namespace Chart

variable {X : Type} [Groupoid.{0} X] {E L : LocalSystem X} (P : E.Flat L)
    (h : ∀ x, Function.Bijective (P.app x))

def inverse : L.Flat E where
  app x := (LinearEquiv.ofBijective (P.app x) (h x)).symm.toLinearMap
  natural {x y} b z := by
    apply (h x).injective
    rw [P.natural]
    exact ((LinearEquiv.ofBijective (P.app x) (h x)).apply_symm_apply _).trans
      (congrArg (L.T b) ((LinearEquiv.ofBijective (P.app y) (h y)).apply_symm_apply _).symm)

theorem left (x : X) (v : E.fiber x) : (inverse P h).app x (P.app x v) = v :=
  (LinearEquiv.ofBijective (P.app x) (h x)).symm_apply_apply _

theorem right (x : X) (v : L.fiber x) : P.app x ((inverse P h).app x v) = v :=
  (LinearEquiv.ofBijective (P.app x) (h x)).apply_symm_apply _

theorem inverseH (a : E.H) : (inverse P h).pushH (P.pushH a) = a := by
  obtain ⟨z,rfl⟩ := E.class_surjective a
  apply congrArg E.classOf
  exact Subtype.ext (funext fun x => funext fun y => funext fun b => left P h x (z.val x y b))

theorem inverseZ (a : E.Z) : (inverse P h).pushZ (P.pushZ a) = a :=
  Subtype.ext (funext fun x => funext fun y => funext fun b => left P h x (a.val x y b))

include h

theorem period_injective : Function.Injective P.pushZ := by
  intro a b e
  exact (inverseZ P h a).symm.trans ((congrArg (inverse P h).pushZ e).trans (inverseZ P h b))

theorem class_injective : Function.Injective P.pushH := by
  intro a b e
  exact (inverseH P h a).symm.trans ((congrArg (inverse P h).pushH e).trans (inverseH P h b))

end Chart


end LeanK6.Divisibility.RootForms
end
