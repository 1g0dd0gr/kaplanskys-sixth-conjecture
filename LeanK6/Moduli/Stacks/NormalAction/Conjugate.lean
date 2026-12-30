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

public import LeanK6.Moduli.Stacks.NormalAction.Display

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.NormalAction
open CategoryTheory LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold GeneralForms Presentations Uniformization
open Set Filter Topology Metric Elliptic
open scoped Classical ContDiff ComplexConjugate RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000


namespace Display
variable {X Y : Manifold} {A B : Orbifold.Atlas} (R : Display X A) (S : Display Y B)

variable {F G : A.Orb ⥤ B.Orb}

def liftToAction (f : R.test.StackLift S.test F) :
    X.test.StackLift Y.test (conjugate R.toAtlas F S.toAction) := by
  refine ⟨f.map,f.hol,?_⟩
  have h := compose (Presentations.reverse (before (Point.map f.map) S.unit))
    (after f.square S.backward)
  change ChartIso _ ((X.test.map ⋙ R.toAtlas) ⋙ F ⋙ S.toAction)
  rw [R.realize]
  exact h

theorem transport (E : LocalSystem B.Orb) (s : E.Semisimple) (a : E.H)
    (h : Charted F) (k : Charted G) (f : R.test.StackLift S.test F)
    (g : R.test.StackLift S.test G) (α : F ⟶ G) {x y : A.Orb} (p : x ⟶ y) :
    (S.presents.canonical.lift E s a).val _ _ (G.map p) =
      E.parallel (α.app x) ((S.presents.canonical.lift E s a).val _ _ (F.map p)) := by
  refine recover_transport R.comparison S.comparison h k α E _ (S.presents.harmonic E s a).1 p ?_
  rw [← S.equal E s a]
  exact Manifold.transport (R.liftToAction S f) (R.charted.comp (h.comp S.backward))
    (R.charted.comp (k.comp S.backward)) (R.liftToAction S g)
    (conjugatePath R.toAtlas α S.toAction) _ _ _ (R.toAction.map p)

end Display

end LeanK6.Divisibility.NormalAction
end

