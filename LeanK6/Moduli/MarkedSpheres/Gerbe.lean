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

public import LeanK6.Moduli.MarkedSpheres.Ambient
public import LeanK6.Moduli.Stacks.Orbifolds.ClutchMonodromy

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}
namespace Grafted
variable {t s n a : ℕ} (J : Join t s n a)
  [NeZero r] (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)

open scoped CategoryTheory.Prod

def identify (r : ℕ) [NeZero r] :
    Cover.Map ((labelled t r).prod (labelled s r)) (normalized J ht hs r) where
  hom := normalizedClutch J ht hs r
  map := id
  equiv g x := (normalized_smul J ht hs g x).symm

def tensorRoots (r : ℕ) [NeZero r] :
    Atlas.Family (sphereAtlas t r) (sphereAtlas s r) (productAtlas J ht hs r) :=
  Action.continuousFamily (A:=labelled t r) (D:=labelled s r)
    (B:=normalized J ht hs r) (identify J ht hs r) continuous_id

def gerbe (r : ℕ) [NeZero r] :
    (sphereAtlas t r).Orb × (sphereAtlas s r).Orb ⥤ (componentAtlas J r).Orb :=
  (tensorRoots J ht hs r).induced ⋙ (normalization J ht hs r).induced

theorem gerbe_paths {p p' : Labelled t r} {q q' : Labelled s r}
    (u : spherePoint p ⟶ spherePoint p') (v : spherePoint q ⟶ spherePoint q') :
    nodePaths J ht hs hn (p,q) (p',q') ((gerbe J ht hs r).map (u ×ₘ v)) =
      (rotations J r).clutch (sphere_paths ht p p' u,sphere_paths hs q q' v) :=
  (node_paths_apply J ht hs hn (p,q) (p',q')
    ((tensorRoots J ht hs r).induced.map (u ×ₘ v))).trans
    (Action.label_family (identify J ht hs r) continuous_id u v)

include hn in
theorem gerbe_ambient {p p' : Labelled t r} {q q' : Labelled s r}
    (u : spherePoint p ⟶ spherePoint p') (v : spherePoint q ⟶ spherePoint q') :
    (ambient J r).induced.map ((gerbe J ht hs r).map (u ×ₘ v)) =
      (rootProjection n r).induced.map ((sphereClutch J r).induced.map (u ×ₘ v)) := by
  apply (root_paths hn (J.glue p q) (J.glue p' q')).injective
  rw [ambient_paths J ht hs hn (p,q) (p',q'),gerbe_paths,joint_commutes,root_paths_project,
    sphere_clutch_paths J ht hs]

def atPair (p : Labelled t r) (q : Labelled s r) : Twisted t r × Twisted s r →*
    ((spherePoint p,spherePoint q) ⟶ (spherePoint p,spherePoint q)) where
  toFun g := (sphere_loops ht p).symm g.1 ×ₘ (sphere_loops hs q).symm g.2
  map_one' := by simp
  map_mul' _ _ := by simp

theorem gerbe_group (p : Labelled t r) (q : Labelled s r) :
    (nodeLoops J ht hs hn (p,q)).toMonoidHom.comp
      (((gerbe J ht hs r).mapVertexGroup (spherePoint p,spherePoint q)).comp (atPair ht hs p q)) =
    (rotations J r).clutch := by
  apply MonoidHom.ext
  rintro ⟨g,h⟩
  change nodePaths J ht hs hn (p,q) (p,q)
    ((gerbe J ht hs r).map ((sphere_paths ht p p).symm g ×ₘ (sphere_paths hs q q).symm h)) = _
  rw [gerbe_paths,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

end Grafted

end LeanK6.Divisibility.Moduli
end
