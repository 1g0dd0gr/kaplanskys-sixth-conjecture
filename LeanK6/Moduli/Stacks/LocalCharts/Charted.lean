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

public import LeanK6.Moduli.Stacks.LocalCharts.Descent
public import LeanK6.Moduli.Stacks.GeneralForms.StackModel

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Presentations
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms
open Set Filter Topology
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000
variable {A B C : Orbifold.Atlas} {P : Test A.Orb} {Q : Test B.Orb} {R : Test C.Orb}

def Charted (F : A.Orb ⥤ B.Orb) : Prop :=
  ∀ ⦃x y : A.Orb⦄ ⦃f : x ⟶ y⦄, Vertical f → Vertical (F.map f)

theorem Charted.id (A : Orbifold.Atlas) : Charted (𝟭 A.Orb) := fun _ _ _ v => v

theorem Charted.comp {F : A.Orb ⥤ B.Orb} {G : B.Orb ⥤ C.Orb} (h : Charted F) (k : Charted G) :
    Charted (F ⋙ G) := fun _ _ _ v => k (h v)

theorem Charted.normalized {F : A.Orb ⥤ B.Orb} (h : Charted F)
    {E : LocalSystem B.Orb} {b : E.Z} (n : Normalized E b) :
    Normalized (E.pull F) (E.pullZ F b) := by
  intro x y g
  obtain ⟨k,e⟩ := h (f:=A.jump g) ⟨g,rfl⟩
  exact (congrArg (b.val _ _) e).trans (n k)

def reverse {X : Type} [Groupoid.{0} X] {F G : X ⥤ A.Orb} (e : ChartIso F G) :
    ChartIso G F where
  arrows := (NatIso.ofComponents (fun p => asIso (e.arrows.app p)) (fun f => e.arrows.naturality f)).inv
  jump x := vertical_inv (e.jump x)

def compose {X : Type} [Groupoid.{0} X] {F G H : X ⥤ A.Orb} (e : ChartIso F G) (d : ChartIso G H) :
    ChartIso F H where
  arrows := e.arrows ≫ d.arrows
  jump x := vertical_comp (e.jump x) (d.jump x)

def before {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y] (u : X ⥤ Y) {F G : Y ⥤ A.Orb}
    (e : ChartIso F G) : ChartIso (u ⋙ F) (u ⋙ G) where
  arrows := Functor.whiskerLeft u e.arrows
  jump x := e.jump (u.obj x)

def after {X : Type} [Groupoid.{0} X] {F G : X ⥤ A.Orb} (e : ChartIso F G)
    {T : A.Orb ⥤ B.Orb} (t : Charted T) : ChartIso (F ⋙ T) (G ⋙ T) where
  arrows := Functor.whiskerRight e.arrows T
  jump x := t (e.jump x)

end LeanK6.Divisibility.Presentations
end
