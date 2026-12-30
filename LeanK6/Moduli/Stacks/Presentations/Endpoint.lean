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

public import LeanK6.Moduli.Stacks.Presentations.Pullback
public import LeanK6.Moduli.Stacks.Orbifolds.CanonicalForms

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

variable {A D Z : MetricPresentation} (f g : Map A D Z) (E : LocalSystem Z.Orb)
    (ss : E.Semisimple) (η : Z.Section E) (h : Z.IsCanonical E ss η)
    {d d' : D.Orb}

include h in
theorem endpoint (α : f.fiber d ⟶ g.fiber d') :
    g.pullback E d' η = A.transport (E.forward α) (f.pullback E d η) := by
  obtain ⟨a,rfl⟩ := h
  have e := A.coefficients.along E a (f.semisimple E ss d) (g.semisimple E ss d')
    (f.canonical E ss a d) (g.canonical E ss a d') α
  rw [f.pullback_harmonic,g.pullback_harmonic,e]
  rfl

theorem comparison_parallel (p : f.family ⟶ g.family) (γ : d ⟶ d') (x : A.Orb)
    (v : E.fiber ((f.fiber d).obj x)) :
    (E.forward (p.app d')).app x ((f.parallel E γ).app x v) =
      (g.parallel E γ).app x ((E.forward (p.app d)).app x v) := by
  have e := congrArg (fun q => E.parallel q v) (NatTrans.congr_app (p.naturality γ) x)
  rw [NatTrans.comp_app,NatTrans.comp_app,E.parallel_comp,E.parallel_comp] at e
  exact e

end Map


end LeanK6.Divisibility.Algebraic.SmoothProperMetricStack
end
