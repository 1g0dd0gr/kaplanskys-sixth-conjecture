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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchMonodromy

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

def rootModelEquivalence (hm : 2 ≤ m) : Point (labelled m r) ≌ (rootAtlas m r).Orb :=
  (sphere_presentation hm).symm.trans (rootEquivalence m r)

def rootModel (hm : 2 ≤ m) : Point (labelled m r) ⥤ (rootAtlas m r).Orb :=
  (rootModelEquivalence hm).functor

instance rootModel_equivalence (hm : 2 ≤ m) : (rootModel (r := r) hm).IsEquivalence :=
  inferInstanceAs (rootModelEquivalence (r := r) hm).functor.IsEquivalence

def modelPoint (p : Labelled m r) : Point (labelled m r) := ⟨p⟩

def modelEdge (p q : Labelled m r) (g : Twisted m r) : modelPoint p ⟶ modelPoint q := g

theorem root_model_obj (hm : 2 ≤ m) (p : Labelled m r) :
    (rootModel hm).obj (modelPoint p) = rootPoint p.proj := rfl

theorem root_model_map (hm : 2 ≤ m) (p q : Labelled m r) (g : Twisted m r) :
    root_paths hm p q ((rootModel hm).map (modelEdge p q g)) = g := by
  have : SimplyConnectedSpace (labelled m r).space := labelled_simply_connected hm
  let u := Action.route (labelled m r) ⟨p⟩ ⟨q⟩ g
  change root_paths hm p q ((rootProjection m r).induced.map u) = g
  rw [root_paths_project]
  exact Action.label_route (labelled m r) ⟨p⟩ ⟨q⟩ g

theorem root_model_inv (hm : 2 ≤ m) (p q : Labelled m r) (u : rootPoint p.proj ⟶ rootPoint q.proj) :
    (rootModel hm).map (modelEdge p q (root_paths hm p q u)) = u :=
  (root_paths hm p q).injective (root_model_map hm p q _)

theorem root_model_pull (hm : 2 ≤ m) (E : LocalSystem (rootAtlas m r).Orb) (p : Labelled m r) :
    Point.rho (E.pull (rootModel hm)) (modelPoint p) = rootMonodromy E hm p := by
  apply MonoidHom.ext
  intro g
  have e : (rootModel hm).map (modelEdge p p g) = (root_loops hm p).symm g :=
    ((root_loops hm p).eq_symm_apply).mpr (root_model_map hm p p g)
  exact congrArg E.T e

theorem root_model_semisimple (hm : 2 ≤ m) (E : LocalSystem (rootAtlas m r).Orb)
    (ss : E.Semisimple) : (E.pull (rootModel hm)).Semisimple :=
  fun x => (ss _).onto (f := (rootModel hm).mapVertexGroup x)
    (fun u => (rootModel hm).map_surjective u)

theorem model_clutch_paths (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p p' : Labelled t r) (q q' : Labelled s r) (g : Twisted t r) (h : Twisted s r) :
    (rootModel hn).map (modelEdge (J.glue p q) (J.glue p' q') (joinMotion J g h)) =
      clutchPath J p p' q q' ((rootModel ht).map (modelEdge p p' g))
        ((rootModel hs).map (modelEdge q q' h)) := by
  apply (root_paths hn (J.glue p q) (J.glue p' q')).injective
  rw [root_model_map,root_clutch_paths J ht hs,root_model_map,root_model_map]
  rfl

theorem model_clutch_square (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p p' : Labelled t r) (q q' : Labelled s r) (g : Twisted t r) (h : Twisted s r) :
    (rootModel hn).map (modelEdge (J.glue p q) (J.glue p' q') (joinMotion J g h)) ≫
      clutchIndex J p' q' =
      clutchIndex J p q ≫ (rootClutch J r).induced.map
        ((rootModel ht).map (modelEdge p p' g) ×ₘ (rootModel hs).map (modelEdge q q' h)) := by
  rw [model_clutch_paths J ht hs,clutchPath,Category.assoc,Category.assoc,IsIso.inv_hom_id]
  exact congrArg (clutchIndex J p q ≫ ·) (Category.comp_id _)

def modelClutchIso (r : ℕ) [NeZero r] (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n) :
    Point.family (labelledClutch J r) ⋙ rootModel hn ≅
      ((rootModel ht).prod (rootModel hs)) ⋙ (rootClutch J r).induced :=
  NatIso.ofComponents (fun x => asIso (clutchIndex J x.1.lift x.2.lift))
    (fun {x y} u => model_clutch_square J ht hs hn x.1.lift y.1.lift x.2.lift y.2.lift u.1 u.2)

theorem model_clutch_H1 (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (E : LocalSystem (rootAtlas n r).Orb) (c : E.H) :
    (E.forward (modelClutchIso J r ht hs hn).hom).pushH
      (E.pullH (Point.family (labelledClutch J r) ⋙ rootModel hn) c) =
      E.pullH (((rootModel ht).prod (rootModel hs)) ⋙ (rootClutch J r).induced) c :=
  E.prism_class (modelClutchIso J r ht hs hn).hom c

end LeanK6.Divisibility.Orbifold
end
