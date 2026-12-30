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

public import LeanK6.Rigidity.BoundaryForms.Gluing

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open Cochain Canonical Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open scoped CategoryTheory.Prod

namespace Gluing

variable {m n s t a r : ℕ} [NeZero r]

def readArrow (hm : 2 ≤ m) (p p' : Labelled m r) {x x' : (rootAtlas m r).Orb}
    (e : x = rootPoint p.proj) (e' : x' = rootPoint p'.proj) (b : x ⟶ x') : Twisted m r :=
  root_paths hm p p' (eqToHom e.symm ≫ b ≫ eqToHom e')

theorem read_pair (J : Join t s n a) (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)
    (p p' : Labelled t r) (q q' : Labelled s r)
    {x x' : (rootAtlas t r).Orb} {y y' : (rootAtlas s r).Orb}
    (i : x = rootPoint p.proj) (i' : x' = rootPoint p'.proj)
    (j : y = rootPoint q.proj) (j' : y' = rootPoint q'.proj)
    (e : (rootClutch J r).induced.obj (x,y) = rootPoint (J.glue p q).proj)
    (e' : (rootClutch J r).induced.obj (x',y') = rootPoint (J.glue p' q').proj)
    (u : x ⟶ x') (v : y ⟶ y') :
    readArrow hn (J.glue p q) (J.glue p' q') e e' ((rootClutch J r).induced.map (u ×ₘ v)) =
      clutchHom r J.sum J.mark J.one (readArrow ht p p' i i' u,readArrow hs q q' j j' v) := by
  subst x x' y y'
  simp only [readArrow,eqToHom_refl,Category.id_comp,Category.comp_id]
  rw [← root_clutch_paths J ht hs hn,clutchPath]
  simp [clutch_index_eq]

variable {D : Type} [Groupoid.{0} D] {hm : 2 ≤ m} {hn : 2 ≤ n}
    {f : Twisted m r →* Twisted n r} (U : Gluing D hm hn f)
    {d d' : D} (γ : d ⟶ d') (p : Labelled m r)

def motion : Twisted n r :=
  readArrow hn ((U.slice d).lift p) ((U.slice d').lift p)
    ((U.slice d).agrees p) ((U.slice d').agrees p) (U.total.map (𝟙 (rootPoint p.proj) ×ₘ γ))

theorem motion_change {g : Twisted m r →* Twisted n r} (e : f = g) :
    (U.change e).motion γ p = U.motion γ p := by subst g; rfl

theorem motion_identity :
    (identity D r hm).motion γ p = 1 := by
  change root_paths hm p p (eqToHom rfl ≫ 𝟙 _ ≫ eqToHom rfl) = _
  simp only [eqToHom_refl,Category.id_comp,root_paths_id]

def parameterMotion (hs : 2 ≤ s) (P : D ⥤ (rootAtlas s r).Orb) : Twisted s r :=
  readArrow hs (representative (P.obj d)) (representative (P.obj d'))
    (projects _).symm (projects _).symm (P.map γ)

theorem motion_outer (J : Join n s t a) (hs : 2 ≤ s) (ht : 2 ≤ t) (P : D ⥤ (rootAtlas s r).Orb) :
    (U.outer J hs ht P).motion γ p =
      clutchHom r J.sum J.mark J.one (U.motion γ p,parameterMotion γ hs P) := by
  unfold outer
  rw [motion_change]
  exact read_pair J hn hs ht ((U.slice d).lift p) ((U.slice d').lift p)
    (representative (P.obj d)) (representative (P.obj d'))
    ((U.slice d).agrees p) ((U.slice d').agrees p) (projects _).symm (projects _).symm
    _ _ (U.total.map (𝟙 (rootPoint p.proj) ×ₘ γ)) (P.map γ)

theorem motion_inner (J : Join s n t a) (hs : 2 ≤ s) (ht : 2 ≤ t) (P : D ⥤ (rootAtlas s r).Orb) :
    (U.inner J hs ht P).motion γ p =
      clutchHom r J.sum J.mark J.one (parameterMotion γ hs P,U.motion γ p) := by
  unfold inner
  rw [motion_change]
  exact read_pair J hs hn ht (representative (P.obj d)) (representative (P.obj d'))
    ((U.slice d).lift p) ((U.slice d').lift p)
    (projects _).symm (projects _).symm ((U.slice d).agrees p) ((U.slice d').agrees p)
    _ _ (P.map γ) (U.total.map (𝟙 (rootPoint p.proj) ×ₘ γ))

end Gluing

end LeanK6.Divisibility.RootForms
end
