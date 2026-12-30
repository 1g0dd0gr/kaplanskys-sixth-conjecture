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

public import LeanK6.ColoredSpheres.Cabling.Sphere
public import LeanK6.SphereIntegrality.Arithmetic.FramedIndex

@[expose] public section
noncomputable section
namespace SphereIntegrality
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere LeanK6.PeriodMaps.Sphere.Geo
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable Geo.SphericalChart
open ColoredDisk ColoredDisk.FramedLifts Latitude
open LocalSystems.Arithmetic
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 6800
set_option maxRecDepth 5400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Puncture.Forget
variable {α : Type} (p : List α) (r : ℕ)

abbrev DiskGroup := FramedLifts.Γ p ⧸ relations p r (MonoidHom.id _)

abbrev toDisk : FramedLifts.Γ p →* DiskGroup p r :=
  toRoot p r (MonoidHom.id _)

theorem toDisk_onto : Function.Surjective (toDisk p r) :=
  QuotientGroup.mk'_surjective _

theorem disk_fg : Group.FG (DiskGroup p r) :=
  quotient_fg p _ (toDisk_onto p r)

theorem test_pow {u} (hu : u ∈ tested p) : toDisk p r (u ^ r) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (OrderedPowers.relation _ _ ⟨u,hu,rfl⟩)

theorem turn_pow {b} (hb : b ∈ turns p) :
    toDisk p r (braid p b ^ r) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (by
    have e : aroundSet p (MonoidHom.id _) = tested p := Set.image_id _
    rw [SphericalChart.relations,e,same_relations]
    exact OrderedPowers.relation _ _ (Or.inl ⟨b,hb,rfl⟩))

theorem winding_pow (z : Torus.Wind (Fin p.length)) : toDisk p r (wind p z ^ r) = 1 :=
  MonoidHom.mem_ker.mp (wind_power p r (N := (toDisk p r).ker)
    (fun i => MonoidHom.mem_ker.mpr (test_pow p r (Or.inr ⟨i,rfl⟩))) z)

theorem framed_pow {b : colored p} (hb : b ∈ pure (colored p))
    (ht : toDisk p r (braid p b ^ r) = 1) (z : Torus.Wind (Fin p.length)) :
    toDisk p r ((braid p b * wind p z) ^ r) = 1 := by
  rw [(wind_commute_pure p b (ordered_positions hb) z).mul_pow, map_mul, ht,
    winding_pow, one_mul]

theorem pole_pow (b : colored p) (z : Torus.Wind (Fin p.length))
    (g : Disk p.length)
    (hb : b.val = g * (twist p.length 0 (p.length-1))⁻¹ * g⁻¹ * twist p.length 0 p.length) :
    toDisk p r ((braid p b * wind p z) ^ r) = 1 := by
  let a := DiskBraids.full p
  let c := (b * a⁻¹)⁻¹
  have ce : c ∈ turns p := by
    refine ⟨g⁻¹,0,p.length-1,by omega,?_⟩
    change (b.val * (twist p.length 0 p.length)⁻¹)⁻¹ = _
    rw [hb,mul_inv_cancel_right,mul_inv_rev,mul_inv_rev,inv_inv,inv_inv,mul_assoc]
  have be : b = c⁻¹ * a := by unfold c; rw [inv_inv,inv_mul_cancel_right]
  have co : Commute c⁻¹ a := by
    apply Subtype.ext
    exact (full_central c.val⁻¹).symm.eq
  rw [be]
  refine framed_pow p r (mul_mem (inv_mem (turns_pure p ce)) (turns_pure p (DiskBraids.full_mem p))) ?_ z
  rw [map_mul,(co.map (braid p)).mul_pow,map_inv,inv_pow,map_mul,map_inv,turn_pow p r ce,
    turn_pow p r (DiskBraids.full_mem p),inv_one,one_mul]

theorem rigid_pow (b : colored p) (z : Torus.Wind (Fin p.length))
    (hb : b.val = (twist p.length 0 p.length)⁻¹) :
    toDisk p r ((braid p b * wind p z) ^ r) = 1 := by
  have he : b = (DiskBraids.full p)⁻¹ := Subtype.ext hb
  rw [he]
  refine framed_pow p r (inv_mem (turns_pure p (DiskBraids.full_mem p))) ?_ z
  rw [map_inv,inv_pow,map_inv,turn_pow p r (DiskBraids.full_mem p),inv_one]

theorem kill_gauge {G : Type} [Group G] (h : 3 ≤ p.length)
    (y : Special.SL (Fin p.length)) (T : DiskGroup p r →* G)
    (triv : ∀ x, framedSpherePush p h y x = 1 → toDisk p r (x^r) = 1 →
      T (toDisk p r x) = 1) :
    (framedSpherePush p h y).ker ≤ (T.comp (toDisk p r)).ker := by
  obtain ⟨stem⟩ := access_pole (p.length-3)
  obtain ⟨u,pos,far⟩ := chosenRadii (p.length-3)
  refine framedSpherePush_ker_le_of_generators p h y _ stem u pos
    (fun i j ne => (show u i < 2*u i by linarith [pos i]).trans (far i j ne)) ?_ ?_
  · intro i
    refine triv _ (gaugeToFramed_killed p h y _) ?_
    obtain ⟨b,z,g,j,H,_,hb,_⟩ := gaugeToFramed_pole_decomp p h stem u pos far i
    rw [H]
    exact pole_pow p r b z g hb
  · refine triv _ (gaugeToFramed_killed p h y _) ?_
    obtain ⟨b,z,H,hb,_⟩ := gaugeToFramed_rigid_decomp p h
    rw [H]
    exact rigid_pow p r b z hb

end SphereIntegrality
end
