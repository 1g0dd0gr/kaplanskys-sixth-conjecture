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

public import LeanK6.Rigidity.AnnularTwists.RealizeCurve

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

variable {α : Type*} (p : List α) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (r : ℕ)

abbrev geometricPowers := OrderedPowers.colored (annularClasses p ∪ markingClasses p) r

theorem turn_mem {t : SphereClasses p} (ht : t ∈ range (cutClass p) ∪ range (markClass p)) :
    t ^ r ∈ classPowers p r := by
  exact OrderedPowers.relation _ r ⟨1,t,ht,by rw [map_one,one_mul,inv_one,mul_one]⟩

include h y

theorem cut_dehn (A : LabeledCut p.length) : cutClass p A ∈ dehnClasses p := by
  obtain ⟨B,eq,hB⟩ := Spin.realize p h y A
  obtain ⟨g,_,e⟩ := LabeledCut.classify p h y A B eq
  have he : cutClass p A = actionHom p h y (braid p g) * cutClass p B *
      (actionHom p h y (braid p g))⁻¹ := by
    rw [cutClass_eq p h y A,cutClass_eq p h y B,e,map_mul,map_mul,map_inv]
    rfl
  rw [he]
  exact dehn_conj p _ hB

theorem dehn_iff (t : SphereClasses p) :
    t ∈ dehnClasses p ↔ ∃ B : LabeledCut p.length,
      t = cutClass p B ∨ t = (cutClass p B)⁻¹ := by
  refine ⟨fun ht => annular_cut p h y t (annular_of_dehn p ht),?_⟩
  rintro ⟨B,rfl|rfl⟩
  · exact cut_dehn p h y B
  exact dehn_inverse p (cut_dehn p h y B)

theorem annular_eq : annularClasses p = dehnClasses p :=
  Set.Subset.antisymm
    (fun _ ht => (dehn_iff p h y _).mpr (annular_cut p h y _ ht)) (annular_of_dehn p)

theorem dehn_le : geometricPowers p r ≤ classPowers p r := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨t,ht,rfl⟩
  rcases ht with ht|hm
  · obtain ⟨B,hb⟩ := annular_cut p h y t ht
    have mem := turn_mem p r (.inl ⟨B,rfl⟩)
    rcases hb with rfl|rfl
    · exact mem
    change (cutClass p B)⁻¹ ^ r ∈ classPowers p r
    rw [inv_pow]
    exact (classPowers p r).inv_mem mem
  exact turn_mem p r (.inr ((marking_eq p h y) ▸ hm))

theorem cut_le : classPowers p r ≤ geometricPowers p r := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨_,⟨f,t,ht,rfl⟩,rfl⟩
  change (classOf p f * t * (classOf p f)⁻¹)^r ∈ geometricPowers p r
  rw [conj_pow]
  apply Subgroup.Normal.conj_mem
  rcases ht with ⟨A,rfl⟩|hm
  · exact OrderedPowers.relation _ r (.inl (annular_of_dehn p (cut_dehn p h y A)))
  exact OrderedPowers.relation _ r (.inr ((marking_eq p h y).symm ▸ hm))

theorem powers_eq : geometricPowers p r = classPowers p r :=
  le_antisymm (dehn_le p h y r) (cut_le p h y r)

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart.FramedMotion.Twists
end
