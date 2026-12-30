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

public import LeanK6.Moduli.RootStacks.Atlases.Change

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

open Presentations GeneralForms
local notation "hm" => (Fact.out : 2 ≤ m)

theorem to_vertical_iff {x y : (rootAtlas m r).Orb} {u : x ⟶ y} :
    Vertical (toCurves.map u) ↔ Vertical u := by
  obtain ⟨x,rfl⟩ := (rootResolution hm).onto x
  obtain ⟨y,rfl⟩ := (rootResolution hm).onto y
  obtain ⟨u,rfl⟩ := (rootResolution hm).proj.map_surjective u
  change Vertical (toCurves.map ((rootModel hm).map (modelEdge x.lift y.lift u))) ↔ _
  rw [to_model]
  exact ((presents m r).basic u).trans ((presents_roots m r).basic u).symm

def fromCurves : (atlas m r).Orb ⥤ (rootAtlas m r).Orb :=
  (presents m r).sectionMap ⋙ rootModel hm

theorem from_vertical {x y : (atlas m r).Orb} {u : x ⟶ y} (h : Vertical u) :
    Vertical (fromCurves.map u) :=
  ((presents_roots m r).basic _).mpr ((presents m r).section_finish u h)

def curveComparison : ChartIso (fromCurves (m:=m) (r:=r) ⋙ toCurves) (𝟭 _) where
  arrows := {
    app x := (presents m r).compare x
    naturality := by
      intro x y u
      let D := presents m r
      have e := D.counit.naturality u
      change toCurves.map ((rootModel hm).map
        (modelEdge (D.choose x).lift (D.choose y).lift (D.sectionMap.map u))) ≫ D.compare y =
          D.compare x ≫ u
      rw [to_model]
      exact e }
  jump := (presents m r).compare_vertical

def rootComparison : ChartIso (toCurves (m:=m) (r:=r) ⋙ fromCurves) (𝟭 _) where
  arrows := {
    app x := toCurves.preimage (curveComparison.arrows.app (toCurves.obj x))
    naturality := by
      intro x y u
      apply toCurves.map_injective
      rw [toCurves.map_comp,toCurves.map_comp,toCurves.map_preimage,toCurves.map_preimage]
      exact curveComparison.arrows.naturality (toCurves.map u) }
  jump x := by
    apply to_vertical_iff.mp
    rw [toCurves.map_preimage]
    exact curveComparison.jump _

theorem rootComparison_map (x : (rootAtlas m r).Orb) :
    toCurves.map (rootComparison.arrows.app x) = curveComparison.arrows.app (toCurves.obj x) :=
  toCurves.map_preimage _

def result : (atlas m r).Orb ≌ (rootAtlas m r).Orb where
  functor := fromCurves
  inverse := toCurves
  unitIso := (NatIso.ofComponents (fun p => asIso (curveComparison.arrows.app p))
    (fun f => curveComparison.arrows.naturality f)).symm
  counitIso := NatIso.ofComponents (fun p => asIso (rootComparison.arrows.app p))
    (fun f => rootComparison.arrows.naturality f)
  functor_unitIso_comp p := by
    apply toCurves.map_injective
    change toCurves.map (fromCurves.map (inv (curveComparison.arrows.app p)) ≫
      rootComparison.arrows.app (fromCurves.obj p)) = toCurves.map (𝟙 _)
    rw [toCurves.map_comp,toCurves.map_id,rootComparison_map]
    exact (curveComparison.arrows.naturality (inv (curveComparison.arrows.app p))).trans
      (IsIso.hom_inv_id _)

instance from_equivalence : (fromCurves (m:=m) (r:=r)).IsEquivalence :=
  inferInstanceAs (result (m:=m) (r:=r)).functor.IsEquivalence

theorem to_admissible : (rootCanonical (r:=r) hm).Admissible (canonical m r) toCurves := by
  apply (rootNormalized hm).reflect
  change (labelCanonical hm).Admissible (canonical m r) (rootModel hm ⋙ toCurves)
  rw [to_square]
  exact canonical_admissible _ _

end LeanK6.Divisibility.RootSpace
end

