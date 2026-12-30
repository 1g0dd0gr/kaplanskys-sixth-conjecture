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

public import LeanK6.Rigidity.CutMonodromy.CutArc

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
variable {Z : Type*} [TopologicalSpace Z] (j : C(SphereSpace p h,Z))

def smoothing (D : Bipartition p.length) : C(Arc.Rim, SphereSpace p h) :=
  (present p (standard D)).arc h y

theorem vanishing_cycle (A : LabeledCut p.length) (hA : A.Stable) :
    ∃ q : Path (sphereBase p h y) (smoothing p h y (A.split hA) Arc.unit),
      around q (Arc.boundary.map (smoothing p h y (A.split hA)).continuous) = turn p h y A := by
  let D := A.split hA
  obtain ⟨q,e⟩ := (present p (standard D)).value h y
  obtain ⟨w,u⟩ := labeled_conjugacy p h y A (standard D) (standard_partition D).symm
  apply LocalSystems.Edge.conjugate_stem q
  apply isConj_iff.mpr
  let l : FundamentalGroup (SphereSpace p h) (sphereBase p h y) :=
    PathClasses.loop (w.map (affineArcMap p h y).continuous)
  exact ⟨l,(congrArg (fun x => l*x*l⁻¹) e).trans u.symm⟩

theorem seen_partitions
    (hn : ∀ D : Bipartition p.length, ∃ c : Z,
      Tendsto (j ∘ smoothing p h y D)
        (Filter.comap (fun z : Arc.Rim => z.val) (𝓝 (0 : ℂ))) (𝓝 c))
    (hm : ∀ i, ∃ c : Z, Tendsto (j ∘ markingArc p h y i 1)
      (Filter.comap (fun z : Arc.Rim => z.val) (𝓝 (0 : ℂ))) (𝓝 c)) :
    LocalSystems.Edge.Seen j (sphereBase p h y)
      (Group.conjugatesOfSet (framedSpherePush p h y '' tested p)) := by
  apply seen_stable_tests p h y j
  rintro _ ⟨_, hx, rfl⟩
  rcases hx with (⟨x,hx,rfl⟩ | ⟨i,rfl⟩)
  · let A := test p x
    have stable : A.Stable := hx
    obtain ⟨c,hc⟩ := hn (A.split stable)
    obtain ⟨q,e⟩ := vanishing_cycle p h y A stable
    have t : turn p h y A = framedSpherePush p h y (nodeLift p x) := by
      rw [turn,push,MonoidHom.comp_apply,test_lift]
    rw [t] at e
    exact seen_arc j (smoothing p h y (A.split stable)) q Arc.boundary _ 1 one_ne_zero
      (e.trans (pow_one _).symm) hc _ (Set.mem_singleton _)
  · obtain ⟨c,hc⟩ := hm i
    exact seen_arc j (markingArc p h y i 1) _ unitCircle _ 1 one_ne_zero
      (markingArc_value p h y i 1) hc _ (Set.mem_singleton _)

end LabeledCut

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
