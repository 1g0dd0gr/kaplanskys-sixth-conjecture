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

public import LeanK6.Moduli.Relabeling.CurveCharts
public import LeanK6.Moduli.Relabeling.CurveCoherence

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

namespace Charts
variable {n : ℕ} (e : m + 1 = n) (d : Partition n)
local instance bigBound : Fact (2 ≤ big e d) := ⟨big_two e d⟩
local instance smallBound : Fact (2 ≤ small e d) := ⟨small_two e d⟩
local notation "J" => boundaryJoin e d
local notation "D" => Moduli.Partitions.cut e d

theorem topological_scale {x : Domain e d r} (u : x ⟶ x) (k : Index m) :
    ((topological e d r).map u).scale (idx (permutation e d) k) =
      (weightAt hm (reconstruct (clutchPoint J Fact.out x.val).val)
        ((normalization J Fact.out Fact.out r).base.map u).val k).val.val := by
  let p := (clutchPoint J (small_two e d) x.val).val
  let a := (normalization J (big_two e d) (small_two e d) r).base.map u
  let c := (position e d).braid
  have t : rotate a.val p = p := congrArg Subtype.val a.property
  change rescale hm (reconstruct (c • p)) (reconstruct (c • p)) (c • p)
      (idx (positions m c) k) *
      (weightAt hm (reconstruct (c • p)) (markingGauge r c a.val)
        (idx (positions m c) k)).val.val = _
  rw [rescale_self,one_mul,reindexed_weight c t]

theorem algebraic_scale {x : Domain e d r} (u : x ⟶ x) (k : Index m) :
    ((algebraic e d r).map u).scale (idx (permutation e d) k) =
      (weightAt hm (reconstruct (clutchPoint J Fact.out x.val).val)
        (Gerbe.ambientArrow J x.val x.val ((source J r).map u)).val k).val.val :=
  (relabel_scale (permutation e d) ((source J r).map u) k).trans
    (ambient_scale J (x:=x.val) ((source J r).map u) k)

theorem scale_eq {x : Domain e d r} (u : x ⟶ x) (i : Index m) :
    ((topological e d r).map u).scale i = ((algebraic e d r).map u).scale i := by
  obtain ⟨k,rfl⟩ := (idx (permutation e d)).surjective i
  rw [topological_scale,algebraic_scale,chart_image]

theorem inertia (x : Domain e d r) (u : x ⟶ x)
    (b : (topological e d r).obj x ⟶ (algebraic e d r).obj x) :
    (topological e d r).map u ≫ b = b ≫ (algebraic e d r).map u :=
  commutes_of_scale (scale_eq e d u) b

def natural (r : ℕ) [NeZero r] : topological e d r ≅ algebraic e d r :=
  Coherence.align (topological e d r) (algebraic e d r) (comparison e d)
    (fun x u => inertia e d x u _)

theorem square {x y : Domain e d r} (u : x ⟶ y) :
    (topological e d r).map u ≫ (natural e d r).hom.app y =
      (natural e d r).hom.app x ≫ (algebraic e d r).map u :=
  (natural e d r).hom.naturality u

end Charts

end LeanK6.Divisibility.RootAlgebra.LabelAction
end

