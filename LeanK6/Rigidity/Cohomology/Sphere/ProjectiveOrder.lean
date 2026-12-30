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

public import LeanK6.Rigidity.Cohomology.Sphere.HomogeneousRelabel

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

section Relabel
variable {m : ℕ}
local instance orderSetoid : Setoid (HomFrames m) := homogeneousSetoid m

theorem reindex_mul (g f : Geo.Perm m) (z : Homogeneous m) :
    relabelClass (g*f) z = relabelClass f (relabelClass g z) := by
  induction z using Quotient.inductionOn
  rfl

theorem reindex_one (z : Homogeneous m) : relabelClass 1 z = z := by
  induction z using Quotient.inductionOn
  rfl

def changeOrder (g : Geo.Perm m) : Homogeneous m ≃ₜ Homogeneous m where
  toFun := relabelClass g
  invFun := relabelClass g⁻¹
  left_inv z := by rw [← reindex_mul,mul_inv_cancel,reindex_one]
  right_inv z := by rw [← reindex_mul,inv_mul_cancel,reindex_one]
  continuous_toFun := relabelClass_cont _
  continuous_invFun := relabelClass_cont _

def affine (m : ℕ) : C(Ordered m,Homogeneous m) where
  toFun x := Quotient.mk' (ofAffine x)
  continuous_toFun := isQuotientMap_quotient_mk'.continuous.comp ofAffine_cont

theorem affine_change (g : Geo.Perm m) (x : Ordered m) :
    affine m (relabel g x) = changeOrder g (affine m x) := rfl

theorem model_affine (h : 3 ≤ m) (x : Ordered m) :
    (byLength m h).model (affine m x) = (byLength m h).normalize x :=
  (byLength m h).model_affine x

theorem model_symm_affine (h : 3 ≤ m) (x : Ordered m) :
    (byLength m h).model.symm ((byLength m h).normalize x) = affine m x :=
  (byLength m h).model.symm_apply_eq.mpr (model_affine h x).symm

theorem affine_surjective (h : 3 ≤ m) : Function.Surjective (affine m) := by
  intro z
  obtain ⟨a,b,v,hv⟩ := (byLength m h).lifts (Path.refl ((byLength m h).model z))
  exact ⟨v 0,(byLength m h).model.injective ((model_affine h _).trans (hv 0))⟩

theorem model_equivariant (h : 3 ≤ m) (g : Geo.Perm m) (z : Homogeneous m) :
    (byLength m h).model (changeOrder g z) =
      (byLength m h).action.move g ((byLength m h).model z) := by
  obtain ⟨x,rfl⟩ := affine_surjective h z
  rw [← affine_change,model_affine,model_affine,(byLength m h).equivariant]

theorem model_symm_equivariant (h : 3 ≤ m) (g : Geo.Perm m) (z : (byLength m h).Space) :
    (byLength m h).model.symm ((byLength m h).action.move g z) =
      changeOrder g ((byLength m h).model.symm z) := by
  apply (byLength m h).model.injective
  rw [Homeomorph.apply_symm_apply,model_equivariant,Homeomorph.apply_symm_apply]

end Relabel

end FramedMotion
end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
