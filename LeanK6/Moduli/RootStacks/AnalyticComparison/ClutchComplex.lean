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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchSquare
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchMorphism
public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleRealize
public import LeanK6.Moduli.RootStacks.Equations.TransportComplex

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open SiteCover
open scoped CategoryTheory.Prod

namespace Framed

def complex (m r : ℕ) [Fact (2 ≤ m)] :
    Framed m r complexPoint ⥤ Moduli.RootCurve m r where
  obj x := x.value.curve
  map f := Frame.Transport.complex f
  map_id x := Frame.Transport.complex_id x.value
  map_comp p q := Frame.Transport.complex_join p q

end Framed

namespace Rule
variable {A B : Atlas} [A.Prestack] [B.Prestack] (F : Rule A B m r)

def rawPoints : Section A complexPoint × Section B complexPoint ⥤ Framed m r complexPoint where
  obj x := F.obj (A.evaluate.obj x.1) (B.evaluate.obj x.2)
  map p := F.map (A.evaluate.map p.1) (B.evaluate.map p.2)
  map_id x := by
    change F.map (A.evaluate.map (𝟙 x.1)) (B.evaluate.map (𝟙 x.2)) = _
    rw [A.evaluate.map_id,B.evaluate.map_id,F.map_id]
  map_comp p q := by
    rw [show (p ≫ q).1 = p.1 ≫ q.1 from rfl,show (p ≫ q).2 = p.2 ≫ q.2 from rfl,
      A.evaluate.map_comp,B.evaluate.map_comp,F.map_comp]

abbrev complexPair := F.rawPoints ⋙ Framed.complex m r

abbrev outputPoints : Section A complexPoint × Section B complexPoint ⥤ Section (roots m r) complexPoint :=
  (F.morphism.app (.mk (op complexPoint))).toFunctor

def compare : F.outputPoints ⋙ evaluateCurve m r ≅ F.complexPair :=
  NatIso.ofComponents (fun x => asIso ((Framed.complex m r).map (F.comparison x.1 x.2)))
    (fun p => by
      have e := congrArg (Framed.complex m r).map (F.comparison_natural p.1 p.2)
      rw [(Framed.complex m r).map_comp,(Framed.complex m r).map_comp] at e
      exact e)

end Rule

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
