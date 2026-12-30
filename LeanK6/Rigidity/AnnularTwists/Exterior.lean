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

public import LeanK6.Rigidity.AnnularTwists.Sides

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

structure Outside (U : Set TwoSphere) (A : Ambient) : Prop where
  opened : IsOpen U
  zero : ((0 : ℂ) : TwoSphere) ∈ U
  pole : ∞ ∈ U
  fixed : ∀ p ∈ U, A p = p

variable {m : ℕ} {U : Set TwoSphere} {F : Ambient}

def Sides (x : Ordered m) (U : Set TwoSphere) : Prop :=
  ∀ i, (center x i : TwoSphere) ∈ U ∧ center x i ≠ 0 ∧
    (((0 : ℂ) : TwoSphere) ∈ connectedComponentIn U ↑(center x i) ∨
      ∞ ∈ connectedComponentIn U ↑(center x i))

namespace Collar

variable (A : Collar)

def Avoids (x : Ordered m) : Prop :=
  ∀ i, (center x i : TwoSphere) ∉ A.point '' shell

def Supported (f : Ambient) : Prop := ∀ p ∈ A.free, f p = p

theorem transport {f : Ambient} (hf : A.Supported f) {x y : Ordered m} (hx : A.Avoids x)
    {T : Ambient} (ht : AffineAt x y T) (left : T A.left = ((0 : ℂ) : TwoSphere))
    (right : T A.right = ∞) :
    Outside (T '' A.free) (T*f*T⁻¹) ∧ Sides y (T '' A.free) := by
  refine ⟨⟨T.isOpenMap _ A.open_free,⟨_,A.left_free,left⟩,⟨_,A.right_free,right⟩,?_⟩,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    change T (f (T.symm (T p))) = _
    rw [T.symm_apply_apply,hf p hp]
  intro i
  have hi : (center x i : TwoSphere) ∈ A.free :=
    fun h => hx i (image_mono band_shell h)
  have hm : (center y i : TwoSphere) ∈ T '' A.free := ⟨_,hi,ht.mark i⟩
  have hn : center y i ≠ 0 := by
    intro h
    have he := T.injective ((ht.mark i).trans ((congrArg OnePoint.some h).trans left.symm))
    exact hx i ⟨_,left_mem,he.symm⟩
  have aux : T '' connectedComponentIn A.free (center x i) ⊆
      connectedComponentIn (T '' A.free) (center y i) :=
    (isPreconnected_connectedComponentIn.image T T.continuous.continuousOn).subset_connectedComponentIn
      ⟨_,mem_connectedComponentIn hi,ht.mark i⟩ (image_mono (connectedComponentIn_subset _ _))
  refine ⟨hm,hn,?_⟩
  rcases A.two_sides (hx i) with h|h
  · exact Or.inl (aux ⟨_,h,left⟩)
  · exact Or.inr (aux ⟨_,h,right⟩)

end Collar

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
