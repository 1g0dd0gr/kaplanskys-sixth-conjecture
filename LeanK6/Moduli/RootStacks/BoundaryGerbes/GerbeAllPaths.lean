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

public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeLoops

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 105000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
variable {S T U V : Site}
open Algebraic RootAlgebra Clutching
open LeanK6.PeriodMaps.Spheres
namespace Gerbe
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open SiteCover RootSpace Orbifold Moduli Moduli.Grafted
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
local notation "O" => complexPoint
local notation "hm" => (Fact.out : 2 ≤ m)

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)
variable {x y : Pair t s r}
local notation "Q" => project J r O


theorem path_split (x y : Pair t s r) (g : Twisted t r × Twisted s r) :
    ((sphere_paths ht x.1 y.1).symm g.1 ×ₘ (sphere_paths hs x.2 y.2).symm g.2) =
      leg x (movePair t s r g y) ≫ step (byMotion g y) := by
  let w := movePair t s r g y
  have a : moves w.1 y.1 (byMotion g y).1 = ⟨g.1,rfl⟩ :=
    Subtype.ext (congrArg Prod.fst (byMotion_charge g y))
  have b : moves w.2 y.2 (byMotion g y).2 = ⟨g.2,rfl⟩ :=
    Subtype.ext (congrArg Prod.snd (byMotion_charge g y))
  rw [step,a,b]
  exact Prod.ext (leg_step x.1 y.1 g.1) (leg_step x.2 y.2 g.2)

theorem path_via (x y : Pair t s r) (g : Twisted t r × Twisted s r) :
    nodePaths J ht hs hn x y ((gerbe J ht hs r).map
      ((sphere_paths ht x.1 y.1).symm g.1 ×ₘ (sphere_paths hs x.2 y.2).symm g.2)) =
      classify J ((Q).map (byMotion g y)) := by
  rw [path_split,CategoryTheory.Functor.map_comp,step_map,
    node_paths_comp J ht hs hn x (movePair t s r g y) y,leg_trivial,one_mul,jump_class]

theorem ambient_path {p p' : Labelled t r} {q q' : Labelled s r}
    (u : spherePoint p ⟶ spherePoint p') (v : spherePoint q ⟶ spherePoint q') :
    (ambient J r).induced.map ((gerbe J ht hs r).map (u ×ₘ v)) =
      (rootProjection n r).induced.map ((sphereClutch J r).induced.map (u ×ₘ v)) := by
  apply (root_paths hn (J.glue p q) (J.glue p' q')).injective
  rw [ambient_paths J ht hs hn (p,q) (p',q'),root_paths_project,sphere_clutch_paths J ht hs]
  let g := (sphere_paths ht p p' u,sphere_paths hs q q' v)
  have w := path_via J (p,q) (p',q') g
  dsimp only [g] at w
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,classify_map,byMotion_charge] at w
  rw [w,joint_commutes]

def projectionIso (r : ℕ) [NeZero r] :
    gerbe J ht hs r ⋙ (ambient J r).induced ≅
      (sphereClutch J r).induced ⋙ (rootProjection n r).induced :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro x y u
    rw [Iso.refl_hom,Iso.refl_hom,Category.comp_id,Category.id_comp]
    exact ambient_path J (p:=((sphereAtlas t r).point x.1).val)
      (p':=((sphereAtlas t r).point y.1).val)
      (q:=((sphereAtlas s r).point x.2).val)
      (q':=((sphereAtlas s r).point y.2).val) u.1 u.2)

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
