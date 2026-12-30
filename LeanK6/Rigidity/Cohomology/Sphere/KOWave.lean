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

public import LeanK6.Rigidity.Cohomology.Sphere.KOWarp

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Optic
open Set Topology Filter
set_option maxHeartbeats 650000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4600
set_option synthInstance.maxHeartbeats 110000
set_option linter.unusedSectionVars false

open scoped unitInterval
open LeanK6.ColoredSpheres.Braid DiskBraids
open Geo Geo.PointCollisions Geo.Sheet Geo.Petal.Pulse Pencil Atlas
set_option linter.unusedVariables false


namespace Meridian


theorem constant {m : ℕ} (c : I → I → Points m) (hc : Continuous (Function.uncurry c))
    (h₀ : ∀ t, c t 0 ∈ U (horizontal m))
    (h₁ : ∀ t, c t 1 ∈ U (horizontal m))
    {x y : Points m} (p : Path x x) (q : Path y y)
    (hp : ∀ u, p u = c 1 u) (hq : ∀ u, q u = c 0 u) :
    (atlas m).T p = (atlas m).T q := by
  let v (t : I) : Path (c t 0) (c t 1) :=
    ⟨⟨c t,hc.comp (continuous_const.prodMk continuous_id)⟩,rfl,rfl⟩
  let D := atlas m
  have hl : IsLocallyConstant (fun t => D.T (v t)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have hey := Charts.Transit.variation c hc (u:=t) (D.reads (v t))
      (i:=horizontal m) (j:=horizontal m) (h₀ t) (h₁ t)
    filter_upwards [hey] with w hw
    have e : D.T (v w) =
        D.val (horizontal m) (c w 0) (c t 0) * D.T (v t) * D.val (horizontal m) (c t 1) (c w 1) :=
      Charts.Transit.unique (v w).continuous (D.reads (v w)) hw
    have g (a b : Points m) (x : a ∈ U (horizontal m)) (y : b ∈ U (horizontal m)) :
        D.val (horizontal m) a b = 1 := by
      change (gauge (horizontal m) a)⁻¹ * gauge (horizontal m) b = 1
      rw [PointCollisions.clear x,PointCollisions.clear y,inv_one,mul_one]
    rw [g _ _ (h₀ w) (h₀ t),g _ _ (h₁ t) (h₁ w),one_mul,mul_one] at e
    exact e
  refine Eq.trans ?_ ((hl.apply_eq_of_preconnectedSpace 1 0).trans ?_)
  · exact same_transport p (v 1) hp
  · exact same_transport (v 0) q (fun t => (hq t).symm)

end Meridian
end LeanK6.PeriodMaps.Sphere.LocalSystems.Arithmetic.Optic
