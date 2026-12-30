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

public import LeanK6.Moduli.RootStacks.Atlases.Slices

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.RootSpace
open CategoryTheory LeanK6.PeriodMaps.Harmonic LeanK6.Divisibility.Orbifold
open Set Filter Topology
open scoped Classical unitInterval
open LeanK6.PeriodMaps.Spheres LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open Moduli Moduli.RootCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 5400
variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

open RootForms
local notation "hm" => (Fact.out : 2 ≤ m)
local notation "Ω" => (stack r (Fact.out : 2 ≤ m))
open BoundaryRigidity
open scoped RealInnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal
open Presentations GeneralForms
variable {n : ℕ} [Fact (2 ≤ n)]
local notation "hn" => (Fact.out : 2 ≤ n)
variable {f : Twisted m r →* Twisted n r}
    (F : Slice (Fact.out : 2 ≤ m) (Fact.out : 2 ≤ n) f)

theorem jump_injective {b c : RootCurve m r} : Function.Injective (jump (x:=b) (y:=c)) := by
  obtain ⟨x,rfl⟩ := Room.left.onto b
  obtain ⟨y,rfl⟩ := Room.left.onto c
  intro a d h
  apply (Room.code x y).injective
  apply Subtype.ext
  rw [←path_jump,←path_jump,h]

theorem label_shift (x : Room m r) :
    fromCurves.map (shift x) ≫ atLabel x = atRoot x.label.proj := by
  unfold atLabel
  rw [← Category.assoc,← Functor.map_comp,Groupoid.comp_inv,fromCurves.map_id,Category.id_comp]

theorem restore {U V : Type} [Groupoid.{0} U] [Groupoid.{0} V]
    (i : U ⥤ V) (j : V ⥤ U) (α : i ⋙ j ⟶ 𝟭 _) {x y : U} (u : x ⟶ y)
    {a b : V} (p : a ⟶ b) (s : i.obj x ⟶ a) (t : i.obj y ⟶ b)
    (h : i.map u ≫ t = s ≫ p) :
    j.map p ≫ j.map (Groupoid.inv t) ≫ α.app y =
      (j.map (Groupoid.inv s) ≫ α.app x) ≫ u := by
  have k : j.map (i.map u) ≫ α.app y = α.app x ≫ u := α.naturality u
  apply (cancel_epi (j.map s)).mp
  rw [← Category.assoc,← j.map_comp,← h,← Category.assoc,← j.map_comp,Category.assoc,
    Groupoid.comp_inv,Category.comp_id,← Category.assoc,← Category.assoc,← j.map_comp,
    Groupoid.comp_inv,j.map_id,Category.id_comp]
  exact k

theorem label_track (x y : Room m r) (p : point x.base ⟶ point y.base) :
    fromCurves.map p ≫ atLabel y =
      atLabel x ≫ (rootModel hm).map (modelEdge x.label y.label (pathEquiv x y p)) := by
  have h := all_paths x y p
  rw [← to_model] at h
  exact restore toCurves fromCurves rootComparison.arrows
    ((rootModel hm).map (modelEdge x.label y.label (pathEquiv x y p))) p (shift x) (shift y) h

theorem comparison_track (x y : Room m r) (p : point x.base ⟶ point y.base) :
    (onCurve F).map p ≫ comparison F y =
      comparison F x ≫ (realize n r).map
        (modelEdge (F.lift x.label) (F.lift y.label) (f (pathEquiv x y p))) := by
  let u := modelEdge x.label y.label (pathEquiv x y p)
  let w := modelEdge (F.lift x.label) (F.lift y.label) (f (pathEquiv x y p))
  have h : F.base.map ((rootModel hm).map u) ≫ F.compare y.label =
      F.compare x.label ≫ (rootModel hn).map w := F.iso.hom.naturality u
  have e : F.base.map (fromCurves.map p) ≫ F.base.map (atLabel y) ≫ F.compare y.label =
      (F.base.map (atLabel x) ≫ F.compare x.label) ≫ (rootModel hn).map w := by
    erw [← Category.assoc,← Functor.map_comp,label_track,Functor.map_comp,Category.assoc,
      h,Category.assoc]
  rw [← to_model]
  exact (toCurves.map_comp _ _).symm.trans
    ((congrArg toCurves.map e).trans (toCurves.map_comp _ _))

theorem paste {A : Type} [Groupoid.{0} A] {a b c d e f : A}
    {u : a ⟶ b} {v : c ⟶ d} {w : e ⟶ f}
    {p : a ⟶ c} {q : b ⟶ d} {s : c ⟶ e} {t : d ⟶ f}
    (h : u ≫ q = p ≫ v) (k : v ≫ t = s ≫ w) :
    u ≫ q ≫ t = (p ≫ s) ≫ w := by
  rw [← Category.assoc,h,Category.assoc,k,Category.assoc]

theorem target_track (x y : Room m r) (p : point x.base ⟶ point y.base)
    (q : point (target F x).base ⟶ point (target F y).base)
    (h : pathEquiv (target F x) (target F y) q = f (pathEquiv x y p)) :
    (onCurve F).map p ≫ toTarget F y = toTarget F x ≫ q := by
  have e := all_paths (target F x) (target F y) q
  rw [h] at e
  exact paste (comparison_track F x y p) e

end LeanK6.Divisibility.RootSpace
end

