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

public import LeanK6.Moduli.NormalizedBoundary.Branches
public import LeanK6.Moduli.NormalizedBoundary.Clutch
public import LeanK6.Moduli.NormalizedBoundary.Recognition

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 64000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical
variable {r : ℕ} [NeZero r]
variable {S T U V : Site}

open LeanK6.PeriodMaps.Spheres SiteCover

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)

theorem essential_of_fixed {W : Ambient n r S} (p : Fixed (Sew.Band.seamCut J) W) :
    Gerbe.essential J W ∈ etaleTopology S := by
  let X := fixedObject p
  have h : X.components = Components.oneAt S.unop (Sew.Band.seamCut J) := rfl
  have k := (image_cover J X).mpr h
  rw [image_eq J X h] at k
  exact k

theorem point_lift_iff (W : Object n r complexPoint) (X : Ambient t r complexPoint)
    (Y : Ambient s r complexPoint) (u : (Gerbe.project J r complexPoint).obj (X,Y) ⟶ W.obj) :
    (∃! v : sew J X Y ⟶ W, v.map = u) ↔ W.index = Sew.Band.seamCut J := by
  have h : (sew J X Y).index = Sew.Band.seamCut J := ((sew J X Y).index_iff _).mpr rfl
  rw [arrow_lift_iff,h,eq_comm]

theorem point_lift {W : Ambient n r complexPoint} (p : Fixed (Sew.Band.seamCut J) W)
    (X : Ambient t r complexPoint) (Y : Ambient s r complexPoint)
    (u : (Gerbe.project J r complexPoint).obj (X,Y) ⟶ W) :
    ∃! v : sew J X Y ⟶ fixedObject p, v.map = u :=
  (point_lift_iff J (fixedObject p) X Y u).mpr (((fixedObject p).index_iff _).mpr rfl)

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
