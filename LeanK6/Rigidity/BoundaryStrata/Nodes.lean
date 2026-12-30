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

public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbePartitions
public import LeanK6.Rigidity.Boundary.Boundary
public import LeanK6.Moduli.Stacks.Orbifolds.ClutchBoundary
public import LeanK6.Moduli.Stacks.Orbifolds.Loops

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Normalization
open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Orbifold Cochain Canonical Harmonic
open Moduli.Partitions Moduli.Grafted
open LeanK6.PeriodMaps.Sphere.Geo
open scoped CategoryTheory.Prod
open scoped Classical

variable {m n r : ℕ} [NeZero r] (e : m+1 = n) (d : Partition n) (hm : 2 ≤ m)

theorem connected_image {A B : Type} [Groupoid.{0} A] [Groupoid.{0} B]
    (F : A ⥤ B) [F.EssSurj] (x : A) (h : ∀ z, Nonempty (x ⟶ z)) :
    ∀ y, Nonempty (F.obj x ⟶ y) :=
  fun y => ⟨F.map (h (F.objPreimage y)).some ≫ (F.objObjPreimageIso y).hom⟩

include hm in
theorem connected (x : Sources e d r) :
    ∀ y : ((Partitions.cut e d).atlas r).Orb, Nonempty (point e d x ⟶ y) := by
  let J := boundaryJoin e d
  let ht := big_two e d
  let hs := small_two e d
  let := normalization_equiv J ht hs hm (r:=r)
  apply connected_image (reindexMap e d r).induced (nodePoint J hs x)
  apply connected_image (normalization J ht hs r).induced (normalizedPoint J ht hs x)
  intro y
  let z : Sources e d r := ((productAtlas J ht hs r).point y).val
  exact ⟨(normalizedPaths J ht hs x z).symm 1⟩

include hm in
theorem chart_injective (E : LocalSystem ((Partitions.cut e d).atlas r).Orb) :
    Function.Injective (E.pullH (pairMap e d r)) := by
  intro a b h
  let x : Sources e d r := (Classical.arbitrary _,Classical.arbitrary _)
  apply E.loop_injective (point e d x) (connected e d hm x)
  apply BoundaryRigidity.boundary_inflation e d x
    (RootComparison.Etale.Gerbe.Partitions.clutch_onto e d hm _)
    (RootComparison.Etale.Gerbe.Partitions.kernel e d hm _)
  let z := (spherePoint x.1,spherePoint x.2)
  have q := congrArg ((E.pull (pairMap e d r)).loopH z) h
  rw [E.loop_pull,E.loop_pull] at q
  obtain ⟨a,rfl⟩ := E.class_surjective a
  obtain ⟨b,rfl⟩ := E.class_surjective b
  exact congrArg (Cochain.restrict ((E.pull (pairMap e d r)).monodromy z)
    (atPair (big_two e d) (small_two e d) x.1 x.2)) q

def inclusion (r : ℕ) [NeZero r] := ((Partitions.cut e d).ambient r).induced

def projections (r : ℕ) [NeZero r] :=
  ((rootProjection (big e d) r).induced.prod (rootProjection (small e d) r).induced)

include hm in
theorem identification :
    pairMap e d r ⋙ inclusion e d r =
      ((sphereClutch (boundaryJoin e d) r).induced ⋙ (rootProjection m r).induced) ⋙
        (rootMarking r (position e d).braid).induced := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) ?_
  intro x y g
  apply heq_of_eq
  let u : Sources e d r :=
    (((sphereAtlas (big e d) r).point x.1).val, ((sphereAtlas (small e d) r).point x.2).val)
  let v : Sources e d r :=
    (((sphereAtlas (big e d) r).point y.1).val, ((sphereAtlas (small e d) r).point y.2).val)
  let J := boundaryJoin e d
  let ht := big_two e d
  let hs := small_two e d
  have a := ambient_change e d u v ((gerbe J ht hs r).map g)
  have b := gerbe_ambient J ht hs hm (p:=u.1) (p':=v.1) (q:=u.2) (q':=v.2) g.1 g.2
  exact a.trans (congrArg (rootMarking r (position e d).braid).induced.map b)

def comparison (r : ℕ) [NeZero r] (hm : 2 ≤ m) :
    pairMap e d r ⋙ inclusion e d r ≅ projections e d r ⋙ rootFace e d r :=
  eqToIso (identification e d hm) ≪≫
    CategoryTheory.Functor.isoWhiskerRight (clutchIso (boundaryJoin e d) r) (rootMarking r (position e d).braid).induced

theorem pull_composite {A B C : Type} [Groupoid.{0} A] [Groupoid.{0} B] [Groupoid.{0} C]
    (E : LocalSystem C) (F : A ⥤ B) (G : B ⥤ C) (a : E.H) :
    E.pullH (F ⋙ G) a = (E.pull G).pullH F (E.pullH G a) := by
  obtain ⟨b,rfl⟩ := E.class_surjective a
  rfl

def product (r : ℕ) [NeZero r] :=
  (rootProjection (big e d) r).induced.asEquivalence.prod
    (rootProjection (small e d) r).induced.asEquivalence

def clutching (r : ℕ) [NeZero r] :
    (rootAtlas (big e d) r).Orb × (rootAtlas (small e d) r).Orb ⥤
      ((Partitions.cut e d).atlas r).Orb :=
  (product e d r).inverse ⋙ pairMap e d r

open CategoryTheory.Functor

def on_charts (r : ℕ) [NeZero r] :
    pairMap e d r ≅ projections e d r ⋙ clutching e d r :=
  (pairMap e d r).leftUnitor.symm ≪≫
    isoWhiskerRight (product e d r).unitIso (pairMap e d r) ≪≫
    associator _ _ _

def square (r : ℕ) [NeZero r] (hm : 2 ≤ m) :
    clutching e d r ⋙ inclusion e d r ≅ rootFace e d r :=
  associator (product e d r).inverse (pairMap e d r) (inclusion e d r) ≪≫
    isoWhiskerLeft (product e d r).inverse (comparison e d r hm) ≪≫
    (associator _ _ _).symm ≪≫ isoWhiskerRight (product e d r).counitIso (rootFace e d r) ≪≫
    (rootFace e d r).leftUnitor

include hm in
theorem gerbe_injective (E : LocalSystem ((Partitions.cut e d).atlas r).Orb) :
    Function.Injective (E.pullH (clutching e d r)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c h
  apply chart_injective e d hm E
  rw [map_zero,← E.prism_class (on_charts e d r).inv c,
    pull_composite E (projections e d r) (clutching e d r),h,map_zero,map_zero]

include hm in
theorem of_product (E : LocalSystem (rootAtlas m r).Orb) (a : E.H)
    (h : E.pullH (rootFace e d r) a = 0) : E.pullH (inclusion e d r) a = 0 := by
  apply gerbe_injective e d hm (E.pull (inclusion e d r))
  rw [map_zero,← pull_composite,← E.prism_class (square e d r hm).inv a,h,map_zero]

end LeanK6.Divisibility.RootForms.Normalization
end
