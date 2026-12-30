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

public import LeanK6.Moduli.Stacks.Orbifolds.ClutchRoots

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

def rootPair (ht : 2 ≤ t) (hs : 2 ≤ s) (p : Labelled t r) (q : Labelled s r) :
    Twisted t r × Twisted s r →*
      ((rootPoint p.proj,rootPoint q.proj) ⟶ (rootPoint p.proj,rootPoint q.proj)) where
  toFun g := (root_loops ht p).symm g.1 ×ₘ (root_loops hs q).symm g.2
  map_one' := Prod.ext (map_one _) (map_one _)
  map_mul' g h := Prod.ext (map_mul _ g.1 h.1) (map_mul _ g.2 h.2)

theorem clutch_group_map (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p : Labelled t r) (q : Labelled s r) :
    ((rootClutch J r).induced.mapVertexGroup (rootPoint p.proj,rootPoint q.proj)).comp
      (rootPair ht hs p q) =
    (graftLoops J hn p q).symm.toMonoidHom.comp (clutchHom r J.sum J.mark J.one) := by
  apply MonoidHom.ext
  rintro ⟨g,h⟩
  apply (graftLoops J hn p q).injective
  change graftLoops J hn p q ((rootClutch J r).induced.map
    ((root_loops ht p).symm g ×ₘ (root_loops hs q).symm h)) =
      graftLoops J hn p q ((graftLoops J hn p q).symm _)
  rw [graft_loops J ht hs,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]

theorem clutch_group_horizontal (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p : Labelled t r) (q : Labelled s r) :
    (((rootClutch J r).horizontal (rootPoint q.proj)).mapVertexGroup (rootPoint p.proj)).comp
      (root_loops ht p).symm.toMonoidHom =
    (graftLoops J hn p q).symm.toMonoidHom.comp (outerHom r J.sum J.mark J.one) := by
  apply MonoidHom.ext
  intro g
  apply (graftLoops J hn p q).injective
  change graftPaths J hn p p q q (((rootClutch J r).horizontal (rootPoint q.proj)).map
    ((root_paths ht p p).symm g)) = graftLoops J hn p q ((graftLoops J hn p q).symm _)
  rw [root_clutch_horizontal J ht hs,Equiv.apply_symm_apply,MulEquiv.apply_symm_apply]

theorem clutch_group_vertical (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p : Labelled t r) (q : Labelled s r) :
    (((rootClutch J r).vertical (rootPoint p.proj)).mapVertexGroup (rootPoint q.proj)).comp
      (root_loops hs q).symm.toMonoidHom =
    (graftLoops J hn p q).symm.toMonoidHom.comp (innerHom r J.sum J.mark) := by
  apply MonoidHom.ext
  intro g
  apply (graftLoops J hn p q).injective
  change graftPaths J hn p p q q (((rootClutch J r).vertical (rootPoint p.proj)).map
    ((root_paths hs q q).symm g)) = graftLoops J hn p q ((graftLoops J hn p q).symm _)
  rw [root_clutch_vertical J ht hs,Equiv.apply_symm_apply,MulEquiv.apply_symm_apply]

theorem clutch_representation {M : Type u} [Monoid M] (ρ : Twisted n r →* M)
    (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n) (p : Labelled t r) (q : Labelled s r) :
    (ρ.comp (graftLoops J hn p q).toMonoidHom).comp
      (((rootClutch J r).induced.mapVertexGroup (rootPoint p.proj,rootPoint q.proj)).comp
        (rootPair ht hs p q)) =
    ρ.comp (clutchHom r J.sum J.mark J.one) := by
  rw [clutch_group_map J ht hs hn]
  apply MonoidHom.ext
  intro g
  exact congrArg ρ ((graftLoops J hn p q).apply_symm_apply _)

def rootMonodromy (E : LocalSystem (rootAtlas m r).Orb) (hm : 2 ≤ m) (p : Labelled m r) :
    Twisted m r →* Module.End ℂ (E.fiber (rootPoint p.proj)) :=
  (E.monodromy (rootPoint p.proj)).comp (root_loops hm p).symm.toMonoidHom

def graftMonodromy (E : LocalSystem (rootAtlas n r).Orb) (hn : 2 ≤ n)
    (p : Labelled t r) (q : Labelled s r) :
    Twisted n r →* Module.End ℂ (E.fiber (rootPoint (J.graft p.proj q.proj))) :=
  (E.monodromy (rootPoint (J.graft p.proj q.proj))).comp (graftLoops J hn p q).symm.toMonoidHom

variable (E : LocalSystem (rootAtlas n r).Orb) (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p : Labelled t r) (q : Labelled s r)

theorem clutch_monodromy :
    ((E.pull (rootClutch J r).induced).monodromy (rootPoint p.proj,rootPoint q.proj)).comp
      (rootPair ht hs p q) =
    (graftMonodromy J E hn p q).comp (clutchHom r J.sum J.mark J.one) :=
  congrArg (E.monodromy (rootPoint (J.graft p.proj q.proj))).comp
    (clutch_group_map J ht hs hn p q)

include hs in
theorem clutch_monodromy_horizontal :
    rootMonodromy (E.pull ((rootClutch J r).horizontal (rootPoint q.proj))) ht p =
    (graftMonodromy J E hn p q).comp (outerHom r J.sum J.mark J.one) :=
  congrArg (E.monodromy (rootPoint (J.graft p.proj q.proj))).comp
    (clutch_group_horizontal J ht hs hn p q)

include ht in
theorem clutch_monodromy_vertical :
    rootMonodromy (E.pull ((rootClutch J r).vertical (rootPoint p.proj))) hs q =
    (graftMonodromy J E hn p q).comp (innerHom r J.sum J.mark) :=
  congrArg (E.monodromy (rootPoint (J.graft p.proj q.proj))).comp
    (clutch_group_vertical J ht hs hn p q)

end LeanK6.Divisibility.Orbifold
end
