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
public import LeanK6.Moduli.RootStacks.Metrics.Curves

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 9500
set_option synthInstance.maxHeartbeats 135000

namespace LeanK6.Divisibility.RootMetric
open Filter Topology Metric
open scoped Classical ContDiff
attribute [local instance] InnerProductSpace.complexToReal

open LeanK6.PeriodMaps.Spheres LeanK6.PeriodMaps.Harmonic
open Algebraic RootAlgebra Moduli Moduli.RootCurve RootSpace
open CategoryTheory LeanK6.ColoredSpheres.Braid.DiskBraids.Cable

variable {m r : ℕ} [NeZero r] [Fact (2 ≤ m)]

open RootComparison.Etale.Bundled
local notation "M" => presentation m r
local notation "K" => kahler (m:=m) (r:=r) Fact.out
open Presentations NormalAction Orbifold RootComparison
open scoped unitInterval

local notation "U" => Algebraic.Presentation.atlas (presentation m r)
local notation "C₀" => RootSpace.atlas m r
local notation "S" => sphereAtlas m r
local notation "R" => refinement m r
local notation "D" => Fibered.PositiveFormStack.metric (metricStack m r) ()
local notation "N" => sphereNormal r (Fact.out : 2 ≤ m)

local notation "L" => labelledSpace r (Fact.out : 2 ≤ m)
local notation "W" => display m r

abbrev toSphere (m r : ℕ) [NeZero r] [Fact (2 ≤ m)] :=
  curves m r ⋙ (display m r).toAction

theorem toSphere_charted : Charted (toSphere m r) := comparison_charted.comp (W).backward

def link {x : (M).Obj} (a : Room m r) (h : a.base = baseCurve m r x) :
    (realize m r).obj (modelPoint a.label) ⟶ (curves m r).obj ((U).vertex x) :=
  RootSpace.shift a ≫ RootSpace.jump (eqToHom h) ≫ overChart x

theorem link_vertical {x : (M).Obj} (a : Room m r) (h : a.base = baseCurve m r x) :
    Vertical (link a h) :=
  vertical_comp (show Vertical (RootSpace.shift a) from shift_jump a)
    (vertical_comp (show Vertical (RootSpace.jump (eqToHom h)) from ⟨_,rfl⟩) (over_vertical x))

variable {x y : (presentation m r).Obj} {a b : Room m r}

theorem arc_square (u : Path x y) (p : Path a b) (h : a.base = baseCurve m r x)
    (k : b.base = baseCurve m r y) (e : ∀ t, (p t).base = baseCurve m r (u t)) :
    arc p ≫ RootSpace.jump (eqToHom k) =
      RootSpace.jump (eqToHom h) ≫ (C₀).segment ⟦u.map (baseCurve m r).continuous⟧ := by
  have w : p.map Room.cont_base =
      (u.map (baseCurve m r).continuous).cast h k := Path.ext (funext e)
  have t := Orbifold.Atlas.Refinement.segment_cast (C₀)
    (Path.Homotopic.Quotient.mk (u.map (baseCurve m r).continuous)) h k
  unfold arc
  rw [w]
  refine (congrArg (· ≫ RootSpace.jump (eqToHom k)) t).trans ?_
  change _ ≫ (C₀).jump (eqToHom k) = _
  simp only [Category.assoc,← Orbifold.Atlas.jump_comp,eqToHom_trans,eqToHom_refl,
    Orbifold.Atlas.jump_id,Category.comp_id]
  rfl

theorem along_link (u : Path x y) (p : Path a b) (h : a.base = baseCurve m r x)
    (k : b.base = baseCurve m r y) (e : ∀ t, (p t).base = baseCurve m r (u t)) :
    (realize m r).map (modelEdge a.label b.label 1) ≫ link b k =
      link a h ≫ (curves m r).map ((U).segment ⟦u⟧) := by
  unfold link
  rw [← Category.assoc,continuous_path p,Category.assoc,← Category.assoc (arc p),
    arc_square u p h k e,Category.assoc,over_segment]
  simp only [Category.assoc]

def ontoSphere {x : (M).Obj} (a : Room m r) (h : a.base = baseCurve m r x) :
    (toSphere m r).obj ((U).vertex x) ⟶ spherePoint a.label :=
  (W).toAction.map (inv (link a h)) ≫ (W).unit.arrows.app (modelPoint a.label)

theorem sphere_vertical (h : a.base = baseCurve m r x) :
    Vertical (ontoSphere a h) :=
  vertical_comp ((W).backward (vertical_inv (link_vertical a h)))
    ((W).unit.jump (modelPoint a.label))

theorem along_label (u : Path x y) (p : Path a b) (h : a.base = baseCurve m r x)
    (k : b.base = baseCurve m r y) (e : ∀ t, (p t).base = baseCurve m r (u t)) :
    (toSphere m r).map ((U).segment ⟦u⟧) ≫ ontoSphere b k =
      ontoSphere a h ≫ (L).test.map.map (modelEdge a.label b.label 1) := by
  have w := along_link u p h k e
  have t : (curves m r).map ((U).segment ⟦u⟧) ≫ inv (link b k) =
      inv (link a h) ≫ (realize m r).map (modelEdge a.label b.label 1) := by
    apply (cancel_mono (link b k)).mp
    rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id,Category.assoc,w,
      IsIso.inv_hom_id_assoc]
  unfold ontoSphere
  change (W).toAction.map ((curves m r).map _) ≫ _ = _
  rw [← Category.assoc,← Functor.map_comp,t,Functor.map_comp,Category.assoc,
    Category.assoc]
  exact congrArg ((W).toAction.map (inv (link a h)) ≫ ·)
    ((W).unit.arrows.naturality (modelEdge a.label b.label 1))

end LeanK6.Divisibility.RootMetric
end
