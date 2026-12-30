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

public import LeanK6.Rigidity.Cohomology.Sphere.HomogeneousTopology

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts
open scoped Classical
set_option maxHeartbeats 1000000

/-- The normalized spherical space and its affine comparison for the framed braid group on
a specified number of marks. -/
structure ByLength (m : ℕ) where
  Space : Type
  top : TopologicalSpace Space
  hausdorff : @T2Space Space top
  action : @Endpoint.Action (Equiv.Perm (Fin m)) Space _ top
  normalize : @ContinuousMap (Ordered m) Space _ top
  equivariant : ∀ g x, normalize (FramedLifts.relabel g x) = action.move g (normalize x)
  fibres : @Special.FibrePaths (Ordered m) Space _ top normalize
  lifts : @Special.UnbasedLifts (Ordered m) Space _ top normalize
  model : @Homeomorph (Homogeneous m) Space _ top
  model_affine : ∀ x, model (@Quotient.mk' _ (homogeneousSetoid m) (ofAffine x)) = normalize x

attribute [instance] ByLength.top ByLength.hausdorff

def byLength (m : ℕ) (h : 3 ≤ m) : ByLength m := by
  rw [show m = (m-3)+3 by omega]
  let n := m-3
  let A := sphericalAction (n:=n) (⊤ : Subgroup (Equiv.Perm (Fin (n+3))))
  refine ⟨F n,inferInstance,inferInstance,?_,normalize n,?_,fibres,unbased,
    homogeneousHomeo (poleCover (n+3)),homNormalize_affine _⟩
  · exact {move := fun g => A.move ⟨g,Subgroup.mem_top g⟩
           mul := fun g t x => A.mul ⟨g,Subgroup.mem_top g⟩ ⟨t,Subgroup.mem_top t⟩ x
           one := A.one}
  · exact fun g x => normalize_equivariant _ ⟨g,Subgroup.mem_top g⟩ x

variable {α : Type*} (p : List α) (h : 3 ≤ p.length)

def lengthAction : Endpoint.Action (young p.get) (byLength p.length h).Space where
  move g := (byLength p.length h).action.move g.val
  mul g t x := (byLength p.length h).action.mul g.val t.val x
  one x := (byLength p.length h).action.one x

abbrev SphereSpace := (Special.sphereAction (young p.get) (lengthAction p h)).Space

def sphereBase (y : Special.SL (Fin p.length)) : SphereSpace p h :=
  (Special.sphereAction (young p.get) (lengthAction p h)).project
    ((byLength p.length h).normalize (Special.affineSource p),y)

def framedSpherePush (y : Special.SL (Fin p.length)) :
    FramedLifts.Γ p →* FundamentalGroup (SphereSpace p h) (sphereBase p h y) :=
  Special.affine_push p (lengthAction p h) (byLength p.length h).normalize
    (fun g x => (byLength p.length h).equivariant g.val x) y

theorem framedSpherePush_surjective (y : Special.SL (Fin p.length)) :
    Function.Surjective (framedSpherePush p h y) :=
  Special.affine_push_surjective_of_fibres p (lengthAction p h) (byLength p.length h).normalize
    (fun g x => (byLength p.length h).equivariant g.val x) y
    (byLength p.length h).fibres (byLength p.length h).lifts

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
