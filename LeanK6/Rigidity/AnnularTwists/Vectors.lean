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

public import LeanK6.Rigidity.AnnularTwists.Agreement
public import LeanK6.Rigidity.AnnularTwists.SmoothMarks
public import LeanK6.Rigidity.AnnularTwists.Tangent

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 7800
set_option maxRecDepth 5600

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
open Filter Topology Metric Set
open ColoredDisk ColoredDisk.FramedLifts Endpoint
open scoped Classical unitInterval OnePoint

open LeanK6.PeriodMaps.Atlas
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open Rotate Latitude

variable {α : Type*} (p : List α)

def vectorDehn : Set (SmoothTangentClasses p) :=
  {g | ∃ (f : tangentHomeos p) (γ : ℝ → TwoSphere) (A : Collar),
    Tube.SimpleClosed γ ∧ Tube.SmoothShell A ∧ (∀ t, A.point (Tube.mid t) = γ t) ∧
    A.Avoids (Start p) ∧ A.Dehn f.val ∧ smoothClassOf p f = g}

theorem dehn_image (hn : 0 < p.length) : smoothIdentify p hn '' dehnClasses p = vectorDehn p := by
  ext g
  constructor
  · rintro ⟨_,⟨f,A,sm,hx,hd,rfl⟩,rfl⟩
    exact ⟨fromAffine p f,_,A,sm.core,sm,fun _ => rfl,hx,hd,
      (smoothIdentify_classOf p hn f).symm⟩
  rintro ⟨f,_,A,_,sm,_,hx,hd,rfl⟩
  let a : framedHomeos p := ⟨f.val,Tube.framed p hx f.property.1 hd.1⟩
  exact ⟨_,⟨a,A,sm,hx,hd,rfl⟩,smoothIdentify_classOf p hn a⟩

abbrev vectorPowers (r : ℕ) := OrderedPowers.colored (vectorDehn p ∪ smoothMarks p) r

theorem powers_image (h : 3 ≤ p.length) (y : Special.SL (Fin p.length)) (r : ℕ) :
    (geometricPowers p r).map (smoothIdentify p (by omega)).toMonoidHom = vectorPowers p r := by
  have hn : 0 < p.length := by omega
  rw [geometricPowers,annular_eq p h y,OrderedPowers.colored,
    Subgroup.map_normalClosure _ (smoothIdentify p hn).toMonoidHom (smoothIdentify p hn).surjective,
    vectorPowers,OrderedPowers.colored,
    ← dehn_image p hn,← marks_image p hn,← image_union,image_image,image_image]
  simp only [MulEquiv.coe_toMonoidHom,map_pow]

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion
open ColoredDisk ColoredDisk.FramedLifts Endpoint

variable {α : Type*} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

theorem vector_relations (r : ℕ) :
    (relations p r (framedSpherePush p h y)).map (vectorIdentify p h y).toMonoidHom =
      Twists.vectorPowers p r := by
  rw [← Twists.powers_image p h y, Twists.powers_eq p h y,← identify_powers p h y,Subgroup.map_map]
  rfl

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion

end
