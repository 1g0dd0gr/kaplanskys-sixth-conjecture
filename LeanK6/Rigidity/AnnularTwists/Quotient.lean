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

public import LeanK6.Rigidity.AnnularTwists.Vectors

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion
open ColoredDisk ColoredDisk.FramedLifts Endpoint

variable {α : Type*} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

variable (r : ℕ)

abbrev RootClasses := SmoothTangentClasses p ⧸ Twists.vectorPowers p r

def rootIdentify : (GroupAt p h y ⧸ relations p r (framedSpherePush p h y)) ≃*
    RootClasses p r :=
  QuotientGroup.congr _ _ (vectorIdentify p h y) (vector_relations p h y r)

theorem rootIdentify_mk (g : GroupAt p h y) :
    rootIdentify p h y r (collapse p r (framedSpherePush p h y) g) =
      QuotientGroup.mk' (Twists.vectorPowers p r) (vectorIdentify p h y g) := rfl

theorem rootIdentify_symm_mk (g : SmoothTangentClasses p) :
    (rootIdentify p h y r).symm (QuotientGroup.mk' (Twists.vectorPowers p r) g) =
      collapse p r (framedSpherePush p h y) ((vectorIdentify p h y).symm g) := rfl

theorem rootIdentify_push {π : young p.get} (A : Representative p π) :
    rootIdentify p h y r (toRoot p r (framedSpherePush p h y) (diskElement p A)) =
      QuotientGroup.mk' (Twists.vectorPowers p r) (smoothClassOf p (fromAffine p (endpoint p A))) := by
  rw [toRoot,MonoidHom.comp_apply,rootIdentify_mk,vectorIdentify_push]

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion
end
