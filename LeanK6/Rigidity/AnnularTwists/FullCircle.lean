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

public import LeanK6.Rigidity.AnnularTwists.Dehn

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

variable {m : ℕ} {x y : Ordered m} {T : Ambient}

def Situated (A : Collar) (x : Ordered m) (S : Finset (Fin m)) : Prop :=
  ∀ i, (i ∈ S → A.left ∈ connectedComponentIn A.free ↑(center x i)) ∧
    (i ∉ S → A.right ∈ connectedComponentIn A.free ↑(center x i))

theorem component_back {V : Set TwoSphere} {u v : TwoSphere}
    (hu : T u ∈ T '' V) (hv : T v ∈ connectedComponentIn (T '' V) (T u)) :
    v ∈ connectedComponentIn V u := by
  let C := connectedComponentIn (T '' V) (T u)
  have e : T.symm '' C ⊆ V := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,rfl⟩ := connectedComponentIn_subset _ _ hz
    rwa [T.symm_apply_apply]
  exact ((isPreconnected_connectedComponentIn.image T.symm T.symm.continuous.continuousOn).subset_connectedComponentIn ⟨_,mem_connectedComponentIn hu,T.symm_apply_apply u⟩ e)
      ⟨_,hv,T.symm_apply_apply v⟩

theorem Collar.situated (A : Collar) (k : AffineAt x y T)
    (left : T A.left = ((0:ℂ):TwoSphere)) (right : T A.right = ∞)
    (s : Sides y (T '' A.free)) : Situated A x (inner (T '' A.free) y) := by
  intro i
  have m : T (center x i) ∈ T '' A.free := (k.mark i).symm ▸ (s i).1
  have e : i ∈ inner (T '' A.free) y ↔
      ((0 : ℂ) : TwoSphere) ∈ connectedComponentIn (T '' A.free) ↑(center y i) := by
    simp [inner]
  constructor
  · intro hi
    apply component_back m
    rw [left,k.mark]
    exact e.mp hi
  intro hi
  apply component_back m
  rw [right,k.mark]
  exact (s i).2.2.resolve_left (mt e.mpr hi)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
