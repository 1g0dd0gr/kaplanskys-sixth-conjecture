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

public import LeanK6.ColoredSpheres.Cabling.Tree
public import LeanK6.ColoredSpheres.Cabling.Marking
public import LeanK6.Rigidity.SphereComparisons.OrderedPeriods

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6200

/-!
§4. The period calculation uses canonical harmonic one-forms, twisted stable
spheres with their real chambers, and semisimplicity of the dual block systems
on the ordered root groups.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable RibbonOperators
open LeanK6.GroundField LeanK6.TraceBounds.AntipodeTrace FourFaces Canonical
open ColoredDisk ColoredDisk.FramedLifts Latitude
open Harmonic
open scoped TensorProduct

variable {J : Type*} [Ring J] [HopfAlgebra ℂ J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[ℂ] SplitAlg ℂ d) (T : Crossing ℂ J)
  (hs : Function.Involutive (HopfAlgebra.antipode ℂ (A := J)))

/-- The action of a framed loop depends only on its braid: the turns of
the frames act trivially. -/
theorem dual_forget (p : List (Fin n)) (h : 3 ≤ p.length)
    (y : Special.SL (Fin p.length)) {r : ℕ} (hr : T.curl ^ r = 1) (g : FramedLifts.Γ p) :
    Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)
        (toRoot p r (framedSpherePush p h y) g) =
      Adjoint.dualAction (artinOf (diagonal e) (T.doubled hs) p) (FramedLifts.forget p g) := by
  change (doubleSphereRoot e T hs p h y hr
      (toRoot p r (framedSpherePush p h y) g)⁻¹).dualMap =
    (artinOf (diagonal e) (T.doubled hs) p (FramedLifts.forget p g)⁻¹).dualMap
  rw [← map_inv (toRoot p r (framedSpherePush p h y)),toRoot,MonoidHom.comp_apply,
    doubleSphereRoot_mk,doubleSphere_push,← map_inv (FramedLifts.forget p)]
  rfl

/-- §4.1. Motions of the ordered marks on the sphere. -/
def diskPeriodLaw (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1)
    (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (z : Period ℂ _ (Module.Dual ℂ (invSpace (doubleWord e p).act)))
    (hz : z.T = Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)) :
    Family.DiskLaw (braidPeriodLaw e T hs r hr p h y z hz) r where
  disk := diskSphere p h y r
  relabel g x := disk_relabel p r (framedSpherePush p h y) g x
  complement c k hk := sphere_complement p h y r c k hk
  read b w g hg := by
    have q : g = orderedIn p b := Subtype.ext hg
    subst q
    rw [diskRoot_mk,motionLift_mk,hz]
    change _ = Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)
      (toRoot p r (framedSpherePush p h y) (FramedLifts.braid p (orderedIn p b)))
    rw [dual_forget,dual_forget,map_mul,forget_wind,mul_one]

/-- §4.1. The dual block systems are semisimple upon restriction to the
ordered root groups. -/
def SemisimpleBlocks : Prop :=
  ∀ (r : ℕ) [NeZero r] (hr : T.curl ^ r = 1) (p : List (Fin n))
    (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)),
    Semisimple ((Adjoint.dualAction (doubleSphereRoot e T hs p h y hr)).comp
      (orderedRoot p h y r).subtype)

/-- §§4.1–4.5. Real chambers and semisimplicity give period primitives for every word. -/
theorem period_primitives_of_real_chambers (t : Theory)
    (spheres : ∀ (r : ℕ) [NeZero r], ∃ M : TwistedSpheres t r, Nonempty (RealChambers M))
    (sem : SemisimpleBlocks e T hs) : OrderedPeriodPrimitives e T hs := by
  intro r _ hr p h y hp z hz
  obtain ⟨M,⟨K⟩⟩ := spheres r
  let D := diskPeriodLaw e T hs r hr p h y z hz
  have ordered : D.disk.range = orderedRoot p h y r := disk_ordered p h y r
  have hD : Semisimple (z.T.comp D.disk) := by
    refine Family.semisimple_range z.T (orderedRoot p h y r).subtype D.disk ?_ ?_ ?_
    · rintro ⟨x,hx⟩
      rw [← ordered] at hx
      exact hx
    · intro x
      exact ⟨⟨D.disk x,ordered ▸ ⟨x,rfl⟩⟩,rfl⟩
    · rw [hz]
      exact sem r hr p h y
  rw [← ordered]
  exact ⟨Family.Vertex.primitives D hp M hD K _ _⟩

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
