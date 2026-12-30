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

public import LeanK6.Moduli.Relabeling.CurveInertia
public import LeanK6.Moduli.Relabeling.CurveCoherence
public import LeanK6.Moduli.MarkedSpheres.Equivalent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical

open Moduli SiteCover
open LeanK6.PeriodMaps.Spheres
variable {m r : ℕ}

open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere.Geo Orbifold

open LeanK6.PeriodMaps.Canonical LeanK6.PeriodMaps.Harmonic
open Moduli.Grafted Moduli.Partitions

variable [Fact (2 ≤ m)] [NeZero r]
local notation "O" => complexPoint
local notation "hm" => (Fact.out : 2 ≤ m)

namespace Marking

def chart (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    Section (roots m r) O ⥤ Orbifold.Action.Chart (rooted m r) :=
  evaluateCurve m r ⋙ (RootCurve.gaugeEquivalence m r).inverse

def original (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    chart m r ⋙ RootCurve.toRoots m r ≅ evaluateCurve m r :=
  CategoryTheory.Functor.isoWhiskerLeft (evaluateCurve m r)
    (RootCurve.gaugeEquivalence m r).counitIso

variable (c : Disk m)

def viaGauge (r : ℕ) [NeZero r] : Section (roots m r) O ⥤ RootCurve m r :=
  chart m r ⋙ (rootMarking r c).base ⋙ RootCurve.toRoots m r

def viaRoots (r : ℕ) [NeZero r] : Section (roots m r) O ⥤ RootCurve m r :=
  (relabel (positions m c) r).lift O ⋙ evaluateCurve m r

def comparison (X : Section (roots m r) O) :
    (viaGauge c r).obj X ≅ (viaRoots c r).obj X :=
  markingIso c X ((chart m r).obj X).val ((original m r).hom.app X).eq

theorem marking_scale {x : Orbifold.Action.Chart (rooted m r)} (u : x ⟶ x) (i : Index m) :
    (((rootMarking r c).base ⋙ RootCurve.toRoots m r).map u).scale (idx (positions m c) i) =
      ((RootCurve.toRoots m r).map u).scale i := by
  let p : Stable m r := x.val
  let z : Gauge m r := u.val
  have k : rotate z p = p := u.property
  change rescale hm (reconstruct (c • p)) (reconstruct (c • p)) (c • p)
      (idx (positions m c) i) *
    (weightAt hm (reconstruct (c • p)) (markingGauge r c z)
      (idx (positions m c) i)).val.val =
    rescale hm (reconstruct p) (reconstruct p) p i *
      (weightAt hm (reconstruct p) z i).val.val
  rw [rescale_self,rescale_self,reindexed_weight c k]

theorem scale_eq {X : Section (roots m r) O} (u : X ⟶ X) (k : Index m) :
    ((viaGauge c r).map u).scale k = ((viaRoots c r).map u).scale k := by
  obtain ⟨i,rfl⟩ := (idx (positions m c)).surjective k
  exact (marking_scale c ((chart m r).map u) i).trans
    ((conjugate_scale ((original m r).hom.naturality u) i).trans
      (relabel_scale (positions m c) u i).symm)

theorem inertia (X : Section (roots m r) O) (u : X ⟶ X)
    (b : (viaGauge c r).obj X ⟶ (viaRoots c r).obj X) :
    (viaGauge c r).map u ≫ b = b ≫ (viaRoots c r).map u :=
  commutes_of_scale (scale_eq c u) b

def natural (r : ℕ) [NeZero r] : viaGauge c r ≅ viaRoots c r :=
  Coherence.align (viaGauge c r) (viaRoots c r) (comparison c) (fun X u => inertia c X u _)

theorem square {X Y : Section (roots m r) O} (u : X ⟶ Y) :
    (viaGauge c r).map u ≫ (natural c r).hom.app Y =
    (natural c r).hom.app X ≫ (viaRoots c r).map u :=
  (natural c r).hom.naturality u

end Marking

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

