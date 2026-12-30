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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchTransport

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps

namespace LeanK6.Divisibility.Orbifold

universe u v w z

open Harmonic Spheres Moduli
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open scoped CategoryTheory.Prod

variable {m r t s n a : ℕ} [NeZero r] (J : Join t s n a)

def Point.unpair (A D : Cover) : Point (A.prod D) ⥤ Point A × Point D where
  obj x := (⟨x.lift.1⟩,⟨x.lift.2⟩)
  map p := p.1 ×ₘ p.2
  map_id _ := rfl
  map_comp _ _ := rfl

def rootProductModel (ht : 2 ≤ t) (hs : 2 ≤ s) :
    Point ((labelled t r).prod (labelled s r)) ⥤ (rootAtlas t r).Orb × (rootAtlas s r).Orb :=
  Point.unpair _ _ ⋙ ((rootModel ht).prod (rootModel hs))

def rootProductResolution (ht : 2 ≤ t) (hs : 2 ≤ s) :
    Resolution (Point ((labelled t r).prod (labelled s r)))
      ((rootAtlas t r).Orb × (rootAtlas s r).Orb) where
  proj := rootProductModel ht hs
  onto := by
    rintro ⟨x,y⟩
    obtain ⟨p,rfl⟩ := (rootResolution ht).onto x
    obtain ⟨q,rfl⟩ := (rootResolution hs).onto y
    exact ⟨⟨(p.lift,q.lift)⟩,rfl⟩
  full := ⟨by
    intro x y u
    obtain ⟨g,hg⟩ := (rootModel ht).map_surjective
      (X := modelPoint x.lift.1) (Y := modelPoint y.lift.1) u.1
    obtain ⟨h,hh⟩ := (rootModel hs).map_surjective
      (X := modelPoint x.lift.2) (Y := modelPoint y.lift.2) u.2
    exact ⟨(g,h),Prod.ext hg hh⟩⟩
  faithful := ⟨by
    intro x y u v e
    exact Prod.ext
      ((rootModel ht).map_injective (X := modelPoint x.lift.1) (Y := modelPoint y.lift.1)
        (congrArg Prod.fst e))
      ((rootModel hs).map_injective (X := modelPoint x.lift.2) (Y := modelPoint y.lift.2)
        (congrArg Prod.snd e))⟩

theorem root_product_finish (ht : 2 ≤ t) (hs : 2 ≤ s)
    {x y : Point ((labelled t r).prod (labelled s r))} (p : x ⟶ y)
    (e : (rootProductModel ht hs).obj x = (rootProductModel ht hs).obj y)
    (hp : (rootProductModel ht hs).map p = eqToHom e) : Point.finish p = x.lift := by
  have f {x y : (rootAtlas t r).Orb × (rootAtlas s r).Orb} (e : x = y) :
      (eqToHom e).1 = eqToHom (congrArg Prod.fst e) ∧
      (eqToHom e).2 = eqToHom (congrArg Prod.snd e) := by
    subst y
    exact ⟨rfl,rfl⟩
  exact Prod.ext
    (root_model_finish ht (x := modelPoint x.lift.1) (y := modelPoint y.lift.1) p.1
      (congrArg Prod.fst e) ((congrArg Prod.fst hp).trans (f e).1))
    (root_model_finish hs (x := modelPoint x.lift.2) (y := modelPoint y.lift.2) p.2
      (congrArg Prod.snd e) ((congrArg Prod.snd hp).trans (f e).2))

def rootProductNormalized (ht : 2 ≤ t) (hs : 2 ≤ s) :
    Resolution.Normalized (rootProductResolution (r := r) ht hs) where
  rep := Point.canonical theory (theory.prod (stack r ht) (stack r hs))
  zero E ss c x :=
    Point.integral_zero theory (theory.prod (stack r ht) (stack r hs)) _
      ((rootProductResolution ht hs).pull_semisimple E ss) (E.pullH (rootProductModel ht hs) c)
      ((rootProductResolution ht hs).liftIdentity x)
      (root_product_finish ht hs _ _ ((rootProductResolution ht hs).proj_identity x))

def rootProductCanonical (ht : 2 ≤ t) (hs : 2 ≤ s) :
    Representatives ((rootAtlas t r).Orb × (rootAtlas s r).Orb) :=
  (rootProductNormalized ht hs).downstairs

theorem root_product_model_eq (r : ℕ) [NeZero r] (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n) :
    Point.map (labelledClutch J r) ⋙ rootModel hn =
      rootProductModel ht hs ⋙ (rootClutch J r).induced :=
  congrArg (fun f => Point.unpair _ _ ⋙ f) (model_clutch_eq J r ht hs hn)

theorem root_clutch_admissible (r : ℕ) [NeZero r] (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n) :
    (rootProductCanonical ht hs).Admissible (rootCanonical hn) (rootClutch J r).induced :=
  (rootProductNormalized ht hs).descend_map (rootNormalized hn)
    (root_product_model_eq J r ht hs hn) (Point.admissible theory _ (clutch_algebraic J r ht hs hn))

end LeanK6.Divisibility.Orbifold
end
