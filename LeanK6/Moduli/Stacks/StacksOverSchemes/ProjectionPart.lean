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

public import LeanK6.Moduli.Stacks.StacksOverSchemes.ProjectionSquare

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

open Orbifold ChartMaps
open Set Topology Filter

namespace Projection

variable {J : GrothendieckTopology Site} {X Y : StackOnSite.{u,v} J}
    {A D B : Presentation}

variable (a : Chart A X.space) (b : Chart D Y.space) (c : Chart B X.space)
    (R : Cover c.atlas ((first X Y).pair a.atlas b.atlas) (A.dim + D.dim))
    (S : Cover c.atlas a.atlas A.dim)

open RefineAtlas
local notation "P" => morph a b c R
variable (d : D.Obj)
local notation "M" => left a c S d

def square : LocalSquare (M) (P).localMap (Choice.compare a c S.iso) where
  app h := liftChange a b c R S d h
  natural h k g := liftChange_square a b c R S d h k g
  continuous i := by
    have hi : Continuous (fun t : ↥((M).base.obj ⁻¹' (P).U i) =>
        (⟨(M).base.obj t.val,t.property⟩ : (P).U i)) :=
      ((M).objects.comp continuous_subtypeVal).subtype_mk _
    apply (B.continuous_arrows _).mpr
    exact junction_continuous a b c R S ((P).sectionAt i |>.continuous.comp hi)
      ((RefineAtlas.point A S.p).continuous.comp continuous_subtypeVal)
      (fun t => over a b c R S d t.property)

variable (T : Cover a.atlas c.atlas B.dim)

include S T in
theorem part (kA : ClosedHermitianForm A) (kD : ClosedHermitianForm D) (y : D.atlas.Orb) :
    ((P).fiber kA kD y).IsEquivalence := by
  let := RefineAtlas.locally A
  let := RefineAtlas.locally D
  let I := (ChartMaps.coordinate A.atlas D.atlas).left (D.atlas.point y)
  let L := proj A S.p
  have hL := projection_equivalence A S.p S.smooth S.etale S.surj
  have hS := Choice.compare_equivalence a c S T
  have H : (L.induced ⋙ (P).fiber kA kD y).IsEquivalence := by
    change ((L.induced ⋙ I.induced) ⋙ (P).localMap.induced).IsEquivalence
    rw [via_induced]
    let η := (square a b c R S (D.atlas.point y)).induced
    let φ : (via L I).induced ⋙ (P).localMap.induced ≅ (Choice.compare a c S.iso).induced :=
      NatIso.ofComponents (fun x => asIso (η.app x)) (fun f => η.naturality f)
    exact CategoryTheory.Functor.isEquivalence_of_iso φ.symm
  exact CategoryTheory.Functor.isEquivalence_of_comp_left L.induced _

end Projection

end LeanK6.Divisibility.Algebraic.Fibered
end
