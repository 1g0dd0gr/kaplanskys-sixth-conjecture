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

public import LeanK6.Rigidity.CutMonodromy.CutPresentation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Filter Set Metric Topology
open scoped Classical BigOperators Topology
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open ColoredDisk ColoredDisk.FramedLifts Geo.Latitude
open LocalSystems.Arithmetic.Curve

namespace LabeledCut
open PointCollisions
variable {α : Type*} (p : List α)
variable (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

theorem ordered_access (g : colored p) (hg : positions p.length g.val = 1) :
    ∃ q : Path (startPoint p.length) (startPoint p.length),
      framedSpherePush p h y (braid p g) = PathClasses.loop (q.map (affineArcMap p h y).continuous) := by
  obtain ⟨a,ha⟩ := PathClasses.onto (braid p g)
  obtain ⟨b,hb⟩ := (deck p).ends_endpoint (startPoint p.length) a
  have one : (deck p).endpoint (startPoint p.length) a = 1 := by
    apply Subtype.ext
    change ((deck p).track (startPoint p.length) (PathClasses.loop a)).val = _
    rw [ha,track,hg]
    rfl
  let q := b.cast rfl (by rw [one,(deck p).one])
  refine ⟨q,?_⟩
  rw [← affineArcMap_loop]
  have e : q.map (deck p).cont = a := Path.ext (funext hb)
  rw [e,ha]

theorem labeled_conjugacy (A B : LabeledCut p.length) (same : A.partition = B.partition) :
    ∃ q : Path (startPoint p.length) (startPoint p.length),
      let l : FundamentalGroup (SphereSpace p h) (sphereBase p h y) := PathClasses.loop (q.map (affineArcMap p h y).continuous)
      turn p h y A = l * turn p h y B * l⁻¹ := by
  obtain ⟨g,hg,e⟩ := classify p h y A B same
  obtain ⟨q,hq⟩ := ordered_access p h y g hg
  rw [hq] at e
  exact ⟨q,e⟩

namespace Presentation
variable {p} {A : LabeledCut p.length} (B : Presentation p A)

def orderedArc : C(Arc.Rim, Ordered p.length) :=
  ⟨fun t => relabel B.labels.val (curve p B.x 1 t),
    (relabel B.labels.val).continuous.comp (curve_cont p B.x 1)⟩

def arc : C(Arc.Rim, SphereSpace p h) :=
  (affineArcMap p h (Special.sign_embed (B.labels.val⁻¹) * y)).comp B.orderedArc

theorem arc_eq : B.arc h y = nodeArc p h y B.x 1 := by
  ext t
  let F := Special.sphereAction (young p.get) (lengthAction p h)
  symm
  apply (F.orbit _ _).mpr
  refine ⟨B.labels,?_⟩
  change F.move B.labels ((byLength p.length h).normalize (curve p B.x 1 t), y) =
    ((byLength p.length h).normalize (relabel B.labels.val (curve p B.x 1 t)),
       Special.sign_embed (B.labels.val⁻¹) * y)
  rw [(byLength p.length h).equivariant]
  rfl

theorem value : ∃ q : Path (sphereBase p h y) (B.arc h y Arc.unit),
    around q (Arc.boundary.map (B.arc h y).continuous) = turn p h y A := by
  rw [B.arc_eq]
  apply LocalSystems.Edge.conjugate_stem
    (((approach p B.x).cast rfl (curve_base p B.x 1)).map (affineArcMap p h y).continuous)
  have e := nodeArc_value p h y B.x 1
  rw [pow_one] at e
  apply isConj_iff.mpr
  refine ⟨framedSpherePush p h y (braid p B.g),?_⟩
  exact Eq.trans (congrArg (fun r => framedSpherePush p h y (braid p B.g) * r *
    (framedSpherePush p h y (braid p B.g))⁻¹) e) (B.turn_eq h y).symm

end Presentation
end LabeledCut

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
