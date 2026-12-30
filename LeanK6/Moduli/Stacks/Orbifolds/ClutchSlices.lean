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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchComparison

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

def graftPaths (hn : 2 ≤ n) (p p' : Labelled t r) (q q' : Labelled s r) :
    (rootPoint (J.graft p.proj q.proj) ⟶ rootPoint (J.graft p'.proj q'.proj)) ≃ Twisted n r :=
  (Iso.homCongr (asIso (clutchIndex J p q)).symm (asIso (clutchIndex J p' q')).symm).trans
    (root_paths hn (J.glue p q) (J.glue p' q'))

theorem graft_paths_comp (hn : 2 ≤ n) (p p' p'' : Labelled t r) (q q' q'' : Labelled s r)
    (u : rootPoint (J.graft p.proj q.proj) ⟶ rootPoint (J.graft p'.proj q'.proj))
    (v : rootPoint (J.graft p'.proj q'.proj) ⟶ rootPoint (J.graft p''.proj q''.proj)) :
    graftPaths J hn p p'' q q'' (u ≫ v) =
      graftPaths J hn p p' q q' u * graftPaths J hn p' p'' q' q'' v := by
  change root_paths hn _ _ (clutchIndex J p q ≫ (u ≫ v) ≫ inv (clutchIndex J p'' q'')) =
    root_paths hn _ _ (clutchIndex J p q ≫ u ≫ inv (clutchIndex J p' q')) *
      root_paths hn _ _ (clutchIndex J p' q' ≫ v ≫ inv (clutchIndex J p'' q''))
  rw [← root_paths_comp]
  simp only [Category.assoc,IsIso.inv_hom_id_assoc]

def graftLoops (hn : 2 ≤ n) (p : Labelled t r) (q : Labelled s r) :
    (rootPoint (J.graft p.proj q.proj) ⟶ rootPoint (J.graft p.proj q.proj)) ≃* Twisted n r where
  __ := graftPaths J hn p p q q
  map_mul' := graft_paths_comp J hn p p p q q q

theorem graft_paths (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p p' : Labelled t r) (q q' : Labelled s r)
    (u : rootPoint p.proj ⟶ rootPoint p'.proj) (v : rootPoint q.proj ⟶ rootPoint q'.proj) :
    graftPaths J hn p p' q q' ((rootClutch J r).induced.map (u ×ₘ v)) =
      clutchHom r J.sum J.mark J.one (root_paths ht p p' u,root_paths hs q q' v) :=
  root_clutch_paths J ht hs hn p p' q q' u v

theorem graft_loops (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p : Labelled t r) (q : Labelled s r)
    (u : rootPoint p.proj ⟶ rootPoint p.proj) (v : rootPoint q.proj ⟶ rootPoint q.proj) :
    graftLoops J hn p q ((rootClutch J r).induced.map (u ×ₘ v)) =
      clutchHom r J.sum J.mark J.one (root_loops ht p u,root_loops hs q v) :=
  graft_paths J ht hs hn p p q q u v

theorem root_paths_id (hm : 2 ≤ m) (p : Labelled m r) :
    root_paths hm p p (𝟙 (rootPoint p.proj)) = 1 := map_one (root_loops hm p)

theorem root_clutch_horizontal (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p p' : Labelled t r) (q : Labelled s r) (u : rootPoint p.proj ⟶ rootPoint p'.proj) :
    graftPaths J hn p p' q q (((rootClutch J r).horizontal (rootPoint q.proj)).map u) =
      outerHom r J.sum J.mark J.one (root_paths ht p p' u) := by
  rw [← Atlas.Family.map_horizontal,graft_paths J ht hs,root_paths_id]
  exact DFunLike.congr_fun (clutch_inl J.sum J.mark J.one) _

theorem root_clutch_vertical (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p : Labelled t r) (q q' : Labelled s r) (v : rootPoint q.proj ⟶ rootPoint q'.proj) :
    graftPaths J hn p p q q' (((rootClutch J r).vertical (rootPoint p.proj)).map v) =
      innerHom r J.sum J.mark (root_paths hs q q' v) := by
  rw [← Atlas.Family.map_vertical,graft_paths J ht hs,root_paths_id]
  exact DFunLike.congr_fun (clutch_inr J.sum J.mark J.one) _

theorem sphere_clutch_horizontal (ht : 2 ≤ t) (hn : 2 ≤ n)
    {p p' : Labelled t r} (q : Labelled s r) (u : spherePoint p ⟶ spherePoint p') :
    sphere_paths hn (J.glue p q) (J.glue p' q)
      (((sphereClutch J r).horizontal (spherePoint q)).map u) =
      outerHom r J.sum J.mark J.one (sphere_paths ht p p' u) :=
  (Action.label_horizontal (labelledClutch J r) J.glue_continuous (spherePoint q) u).trans
    (DFunLike.congr_fun (clutch_inl J.sum J.mark J.one) _)

theorem sphere_clutch_vertical (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p : Labelled t r) {q q' : Labelled s r} (v : spherePoint q ⟶ spherePoint q') :
    sphere_paths hn (J.glue p q) (J.glue p q')
      (((sphereClutch J r).vertical (spherePoint p)).map v) =
      innerHom r J.sum J.mark (sphere_paths hs q q' v) :=
  (Action.label_vertical (labelledClutch J r) J.glue_continuous (spherePoint p) v).trans
    (DFunLike.congr_fun (clutch_inr J.sum J.mark J.one) _)

end LeanK6.Divisibility.Orbifold
end
