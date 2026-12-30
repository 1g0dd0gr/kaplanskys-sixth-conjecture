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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.OrderedMarkings
public import LeanK6.Moduli.Stacks.StacksOverSchemes.MetricJet

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.Fibered
open CategoryTheory
open scoped CategoryTheory.Prod Classical
set_option synthInstance.maxSize 7000

universe u v

namespace PositiveFormStack

def withMetric (T : PositiveFormStack.{u,v}) (k : ∀ i, ClosedHermitianForm (T.part i)) :
    PositiveFormStack.{u,v} := { T with metric := k }

namespace Points
open Orbifold

variable {T : PositiveFormStack.{u,v}} (k : ∀ i, ClosedHermitianForm (T.part i))
    (E : System T) (ss : E.Semisimple) (a : E.H) (x : T.points) (u : T.tangent x)

theorem evaluate_metric :
    evaluate E (harmonic E ss a) x u =
      evaluate (Z:=T.withMetric k) E (harmonic (Z:=T.withMetric k) E ss a) x u := by
  refine congrArg ((T.stack.fromAtlas E).app (T.stack.complexPoints.obj x)) ?_
  let i := T.liftIndex x
  let M := T.stack.toAtlas E
  let p := T.liftPoint x
  let v := (T.toSmoothProperEtaleStack.deformationEquiv (T.liftIso x)).symm u
  exact (T.metric i).omega_jet_eq (k i) p (M.pull (T.stack.dm.includePart i))
    (T.stack.dm.piece M (T.stack.toAtlas_semisimple E ss) i)
    (M.pullH (T.stack.dm.includePart i) (classEquiv E a)) v

theorem harmonic_metric :
    evaluate E (harmonic E ss a) =
      evaluate (Z:=T.withMetric k) E (harmonic (Z:=T.withMetric k) E ss a) :=
  funext fun y => funext fun v => evaluate_metric k E ss a y v

variable {A D : PositiveFormStack.{u,v}} (f : Map A D T) (d : D.points)
    (g : ∀ i, ClosedHermitianForm (A.part i)) (j : ∀ i, ClosedHermitianForm (D.part i))

theorem pullback_metric :
    pullback f E (harmonic E ss a) d =
      pullback (A:=A.withMetric g) (D:=D.withMetric j) (Z:=T.withMetric k) f E
        (harmonic (Z:=T.withMetric k) E ss a) d := by
  funext y v
  exact evaluate_metric k E ss a (value f y d) (differential f y d v)

end Points

end PositiveFormStack


end LeanK6.Divisibility.Algebraic.Fibered
end
