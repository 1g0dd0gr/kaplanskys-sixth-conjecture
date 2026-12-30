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
public import LeanK6.Moduli.RootStacks.Transfer.Parts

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


variable (E : LocalSystem Z.Orb) (s : E.Semisimple) (a : E.H)
    {d e : D.Orb} (γ : d ⟶ e)

include s

theorem all_paths :
    Equation (A.stack.dm.normal i) E a
      (Functor.whiskerLeft (π₀) (Stack.trajectory (F) γ)) := by
  let M := D.stack.complexEquivalence
  let D₀ := fun x => D.stack.toPoint (M.inverse.obj x)
  let t : D.stack.Path (D₀ d) (D₀ e) := D.stack.toOrb.map (M.inverse.map γ)
  let T := (Stack.present (F)).family
  have h : T.map t ≫ T.map (M.counitIso.hom.app e) =
      T.map (M.counitIso.hom.app d) ≫ T.map γ := by
    rw [← T.map_comp,← T.map_comp]
    exact congrArg T.map (M.counitIso.hom.naturality γ)
  refine (on_chart f i E s a t).square
    (Functor.whiskerLeft (π₀) (T.map (M.counitIso.hom.app d)))
    (Functor.whiskerLeft (π₀) (T.map (M.counitIso.hom.app e))) (fun x => ?_)
  exact congrArg (fun u => u.app ((π₀).obj x)) h

end LeanK6.Divisibility.RootTransfer
end
