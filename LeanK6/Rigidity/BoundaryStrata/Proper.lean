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

public import LeanK6.Rigidity.BoundaryStrata.Projection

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

theorem compact_component (r : ℕ) [NeZero r] : CompactSpace (components e r d).Obj := by
  have : CompactSpace (Marked (boundaryJoin e d) r) := by
    exact isCompact_iff_compactSpace.mp (((closed_boundary (boundaryJoin e d) (small_two e d)).preimage
      (Moduli.quotient (m:=m) (r:=r)).continuous).isCompact)
  have : CompactSpace ((Partitions.cut e d).atlasCover r).space :=
    (markHomeo e d r).compactSpace
  exact (Action.chartHomeo ((Partitions.cut e d).atlasCover r)).symm.compactSpace

theorem compact_divisor (r : ℕ) [NeZero r] : CompactSpace (divisor e r).Obj := by
  have : ∀ j, CompactSpace (components e r j).Obj := fun j => compact_component e j r
  exact inferInstanceAs (CompactSpace (Σ j, (components e r j).Obj))

theorem proper : IsProperMap (projection e r).base.obj := by
  have : CompactSpace (divisor e r).Obj := compact_divisor e r
  have : T2Space (rooted m r).space := inferInstanceAs (T2Space (Stable m r))
  have : T2Space (rootAtlas m r).Obj := (Action.chartHomeo (rooted m r)).symm.t2Space
  exact (projection e r).objects.isProperMap

theorem finite_fiber (x : (rootAtlas m r).Obj) :
    Set.Finite ((projection e r).base.obj ⁻¹' {x}) := by
  let g : ((projection e r).base.obj ⁻¹' {x}) → (reconstruct x.val).Node :=
    fun y => fiber e x.val ⟨y.val,congrArg Action.Chart.val y.property⟩
  have hg : Function.Injective g := by
    intro u v h
    apply Subtype.ext
    exact congrArg (fun y : {z : (divisor e r).Obj // forgetNode e z = x.val} => y.val)
      ((fiber e x.val).injective h)
  exact Finite.of_injective g hg

theorem image_iff (x : (rootAtlas m r).Obj) :
    x ∈ Set.range (projection e r).base.obj ↔ x.val ∉ Set.range Roots.toStable := by
  rw [← image e x.val]
  exact ⟨fun ⟨y,h⟩ => ⟨y,congrArg Action.Chart.val h⟩,
    fun ⟨y,h⟩ => ⟨y,congrArg Action.Chart.mk h⟩⟩

end LeanK6.Divisibility.RootForms.Normalization
end
