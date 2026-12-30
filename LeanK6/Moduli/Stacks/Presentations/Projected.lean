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

public import LeanK6.Moduli.Stacks.Presentations.CentreBranch
public import LeanK6.Moduli.Stacks.Presentations.Pullback

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic.SmoothProperMetricStack
open CategoryTheory Orbifold Uniformization ChartMaps Topology Filter Set
open scoped Classical ContDiff CategoryTheory.Prod
attribute [local instance] InnerProductSpace.complexToReal
set_option synthInstance.maxSize 7200
set_option maxHeartbeats 1400000
open Orbifold.Coproduct

namespace Map

variable {A D Z : MetricPresentation} (f : Map A D Z)
    (E : LocalSystem Z.Orb) (ss : E.Semisimple) (η : Z.Section E)
    (hη : Z.IsCanonical E ss η) (i : A.I) (j : D.I) (x : (A.part i).Obj) (d : (D.part j).Obj)

include hη in
theorem on_lift (g : (f.alg i j).LocalGerm (A.metric i) (Z.metric (f.target i j)) x d)
    (h : g.Anchored) (v : (A.part i).V) :
    f.pullback E ((D.includePart j).obj ((D.part j).atlas.vertex d)) η i
        ((A.part i).atlas.vertex x) v =
      (η (f.target i j)).val ((Z.part (f.target i j)).atlas.vertex ((f.alg i j).value x d))
        (fderiv ℂ g.φ 0 v) := by
  obtain ⟨a,rfl⟩ := hη
  rw [f.pullback_harmonic]
  let y := (Z.part (f.target i j)).atlas.vertex ((f.alg i j).value x d)
  have e := f.formula E ss a i j ((D.part j).atlas.vertex d) ((A.part i).atlas.vertex x)
    ((f.alg i j).centreBranch (A.metric i) (D.metric j) (Z.metric (f.target i j)) x d g h) v
  exact e.trans ((congrArg (fun q => E.T q ((Z.harmonic E ss a (f.target i j)).val y
    (fderiv ℂ g.φ 0 v))) ((Z.includePart _).map_id y)).trans (E.id _ _))

end Map


end LeanK6.Divisibility.Algebraic.SmoothProperMetricStack
end
