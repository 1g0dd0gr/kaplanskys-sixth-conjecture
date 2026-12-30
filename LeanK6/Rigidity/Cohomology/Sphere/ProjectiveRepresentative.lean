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

public import LeanK6.Rigidity.Cohomology.Sphere.ProjectiveRoutes
public import LeanK6.Rigidity.Cohomology.Sphere.MarkedTransport

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval

namespace FramedMotion

variable {α : Type*} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

abbrev Representative (g : young p.get) :=
  DiskIsotopy (Special.affineSource p) (relabel g.val (Special.affineSource p))

def diskElement {g : young p.get} (A : Representative p g) : FramedLifts.Γ p :=
  disk p A.trail

def mappingElement {g : young p.get} (A : Representative p g) : MappingClass p h :=
  ⟨g,Quotient.mk _ (onSphere p h A.trail)⟩

theorem compare_representative {g : young p.get} (A : Representative p g) :
    compare p h y (framedSpherePush p h y (diskElement p A)) = mappingElement p h A :=
  compare_disk p h y _ _

theorem represent_mapping (c : MappingClass p h) :
    ∃ A : Representative p c.1, mappingElement p h A = c := by
  rcases c with ⟨g,w⟩
  induction w using Quotient.inductionOn with
  | _ w =>
    obtain ⟨a,ha⟩ := affine_lift p h g w
    obtain ⟨A,hA,_⟩ := DiskIsotopy.exists_trail a
    refine ⟨A,?_⟩
    rw [mappingElement,hA]
    exact congrArg (fun u => (⟨g,u⟩ : MappingClass p h)) (Quotient.sound ha)

theorem represent (c : GroupAt p h y) :
    ∃ g : young p.get, ∃ A : Representative p g,
      framedSpherePush p h y (diskElement p A) = c := by
  obtain ⟨A,hA⟩ := represent_mapping p h (compare p h y c)
  exact ⟨_,A,(compare p h y).injective ((compare_representative p h y A).trans hA)⟩

theorem mark_action {g : young p.get} (A : Representative p g) (i : Fin p.length) :
    A.sphere 1 (center (Special.affineSource p) i) =
      (center (Special.affineSource p) (g.val i) : TwoSphere) ∧
    deriv (A.family.move 1) (center (Special.affineSource p) i) *
      tangent (Special.affineSource p) i = tangent (Special.affineSource p) (g.val i) :=
  ⟨A.sphere_target i,(A.ends i).2⟩

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
