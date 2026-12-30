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

public import LeanK6.Moduli.Stacks.FiniteDescent.Monodromy

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.FiniteDescent
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations
open Set Filter Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 960000
variable {A B C : Orbifold.Atlas} {P : Test A.Orb} {Q : Test B.Orb} {R : Test C.Orb}

variable {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y] {F : Y ⥤ X}

variable {E : LocalSystem X} {b : E.Z} {H : (E.pull F).Z}

structure Primitive (E : LocalSystem X) (b : E.Z) (H : (E.pull F).Z) where
  values : ∀ y, E.fiber (F.obj y)
  correction : (E.pull F).delta values = E.pullZ F b - H

namespace Primitive

theorem exists_of_class (e : (E.pull F).classOf H = E.pullH F (E.classOf b)) :
    Nonempty (Primitive (F:=F) E b H) := by
  obtain ⟨g,h⟩ := (Submodule.Quotient.eq (LinearMap.range (E.pull F).delta)).mp
    (show (E.pull F).classOf (E.pullZ F b) = (E.pull F).classOf H from e.symm)
  exact ⟨⟨g,h⟩⟩

variable (w : Primitive (F:=F) E b H)

theorem path {x y : Y} (u : x ⟶ y) :
    w.values x - E.T (F.map u) (w.values y) = b.val _ _ (F.map u) - (show E.fiber (F.obj x) from H.val _ _ u) :=
  congrArg (fun c : (E.pull F).Z => c.val x y u) w.correction

def value {x : X} {y : Y} (a : x ⟶ F.obj y) := b.val _ _ a + E.T a (w.values y)

theorem along {x y : X} {s t : Y} (p : x ⟶ y) (q : s ⟶ t)
    (l : x ⟶ F.obj s) (r : y ⟶ F.obj t) (k : l ≫ F.map q = p ≫ r) :
    w.value l + E.T l (H.val _ _ q) = b.val _ _ p + E.T p (w.value r) := by
  have e := congrArg (b.val _ _) k
  rw [b.property,b.property] at e
  have c := congrArg (E.T l) (w.path q)
  rw [map_sub,map_sub,← E.comp,k,E.comp] at c
  unfold value
  rw [map_add]
  calc
    _ = b.val _ _ l + E.T l (b.val _ _ (F.map q)) + E.T p (E.T r (w.values t)) := by
      rw [eq_add_of_sub_eq c]
      abel
    _ = _ := by rw [e,add_assoc]

end Primitive

end LeanK6.Divisibility.FiniteDescent
end

