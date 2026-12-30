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

public import LeanK6.Moduli.Stacks.StackMaps.WeakRefinementOps
public import LeanK6.Moduli.Stacks.Presentations.Points

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Algebraic
open Set Filter Topology
open scoped ContDiff
open CategoryTheory

namespace Presentation

instance continuousOps (P : Presentation) : P.atlas.ContinuousOps where
  inverse := by
    intro T _ x y g hg
    apply (P.continuous_arrows _).mpr
    simp only [← Groupoid.inv_eq_inv]
    exact P.i.continuous.comp (P.continuous_code.comp hg)
  compose := by
    intro T _ x y z g h hg hh
    have cg : Continuous (fun t => P.raw (g t)) := P.continuous_code.comp hg
    have ch : Continuous (fun t => P.raw (h t)) := P.continuous_code.comp hh
    have e : Continuous (fun t => Sum.elim (P.raw (g t)).val (P.raw (h t)).val) := by
      refine continuous_pi fun j => ?_
      cases j with
      | inl i => exact (continuous_apply i).comp cg.subtypeVal
      | inr i => exact (continuous_apply i).comp ch.subtypeVal
    apply (P.continuous_arrows _).mpr
    exact (continuous_pi fun j =>
      (PolynomialData.smooth (d:=∞) (P.product j)).continuous.comp e).subtype_mk _

end Presentation

end LeanK6.Divisibility.Algebraic
end
