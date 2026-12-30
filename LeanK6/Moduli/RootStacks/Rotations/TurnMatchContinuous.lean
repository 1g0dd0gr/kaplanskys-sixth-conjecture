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

public import LeanK6.Moduli.RootStacks.Rotations.TurnMatchScale

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 134000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement


open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed
open scoped Pseudofunctor.StrongTrans

variable {S T U V : Site} {r : ℕ} [NeZero r]
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩

open RootComparison RootComparison.Etale.Bundled SiteCover
open scoped CategoryTheory.Prod

variable {W : Affine} {u : Algebraic.Regular W (domain3 r)}
  {v : Algebraic.Regular W (Bundle.objects 3 r)}
  (p : Algebraic.Fibered.Lift (atlasFamily 3 r) (input r) u v)

theorem coefficient_algebraic (k : Index 3) :
    ∃ b : W.Coord, ∀ x : W.C, Affine.evaluate x b = (matchArrow (p.app x)).scale k := by
  obtain ⟨b,hb⟩ := scale_polynomial (p.app W.universal) k
  refine ⟨b,fun x => ?_⟩
  have h := restrict_scale (p.app W.universal) (Affine.evaluate x)
    (p.app (Affine.push (Affine.evaluate x) W.universal))
    (u.push_app _ _) (v.push_app _ _) (p.natural _ W.universal) k
  have a := (hb (Affine.evaluate x)).trans h
  rwa [Affine.push_evaluate] at a

theorem matchArrow_continuous : Continuous (fun w : W.C => pack (matchArrow (p.app w))) := by
  let e := (Affine.homeo (Bundle.objects 3 r) (Bundle.objects 3 r)).continuous.comp u.continuous
  have l := (realization 3 r).continuous.comp e.fst
  refine RootSpace.arrows_continuous ((realization 3 r).continuous.comp v.continuous)
    (object_continuous.comp l) _ (fun k => ?_)
  obtain ⟨b,h⟩ := coefficient_algebraic p k
  exact (Gather.continuous_evaluation b).congr h

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
