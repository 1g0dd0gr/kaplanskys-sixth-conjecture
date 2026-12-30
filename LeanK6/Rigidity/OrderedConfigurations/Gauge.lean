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

public import LeanK6.Rigidity.OrderedConfigurations.Normal
public import LeanK6.Rigidity.Cohomology.Sphere.Representation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 6200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Ordered
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo SphericalChart
open LeanK6.PeriodMaps.Puncture.Forget
open scoped Classical

variable {m n r : ℕ}

open LeanK6.PeriodMaps LeanK6.PeriodMaps.Sphere
open ColoredDisk ColoredDisk.FramedLifts Latitude

variable {α : Type} (p : List α)

variable (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))

theorem hidden_gauge (r : ℕ) : (framedSpherePush p h y).ker ≤ hidden p r := by
  obtain ⟨stem⟩ := access_pole (p.length-3)
  obtain ⟨s,pos,far⟩ := chosenRadii (p.length-3)
  rw [← QuotientGroup.ker_mk' (hidden p r)]
  refine framedSpherePush_ker_le_of_generators p h y (QuotientGroup.mk' (hidden p r)) stem s pos
    (fun i j ne => (show s i < 2*s i by linarith [pos i]).trans (far i j ne)) ?_ ?_
  · intro i
    obtain ⟨b,z,g,j,e,hj,hb,hz⟩ := gaugeToFramed_pole_decomp p h stem s pos far i
    rw [e,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
    let a := (punctured g)⁻¹ * middle p.length
    have ha : orderedIn p a = b := by
      apply Subtype.ext
      change (g * twist p.length 0 (p.length-1) * g⁻¹)⁻¹ * twist p.length 0 p.length = b.val
      rw [hb,mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
    have hc : Pole (by omega) (a,z) := by
      refine ⟨g,rfl,?_⟩
      intro l
      change (z l).toAdd = if l = positions p.length g ⟨p.length-1,by omega⟩ then -2 else 0
      rw [hz,hj]
    exact ⟨_,ignored_pole (by omega) hc,by rw [motionLift_mk,ha]⟩
  · obtain ⟨b,z,e,hb,hz⟩ := gaugeToFramed_rigid_decomp p h
    rw [e,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
    have ha : orderedIn p (middle p.length)⁻¹ = b := Subtype.ext hb.symm
    exact ⟨((middle p.length)⁻¹,z),ignored_rigid ⟨rfl,hz⟩,by rw [motionLift_mk,ha]⟩

variable (r : ℕ)

theorem hidden_relations :
    SphericalChart.relations p r (framedSpherePush p h y) ≤ (hidden p r).map (framedSpherePush p h y) := by
  have : ((hidden p r).map (framedSpherePush p h y)).Normal :=
    (hidden_normal p r).map _ (framedSpherePush_surjective p h y)
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
  exact ⟨a^r,hidden_powers p (OrderedPowers.relation _ _ ha),map_pow _ _ _⟩

theorem hidden_projection {g : FramedLifts.Γ p}
    (hg : toRoot p r (framedSpherePush p h y) g = 1) : g ∈ hidden p r := by
  have a : framedSpherePush p h y g ∈ SphericalChart.relations p r (framedSpherePush p h y) :=
    (QuotientGroup.eq_one_iff _).mp hg
  rw [← Subgroup.comap_map_eq_self (hidden_gauge p h y r)]
  exact hidden_relations p h y r a

variable [NeZero r]

theorem discard_kernel {x : Twisted p.length r} (hx : diskSphere p h y r x = 1) (c : Disk p.length) :
    discard r p.length (conjDisk r c x) = 1 := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective _ x
  have a : motionLift p x ∈ hidden p r := hidden_projection p h y r hx
  have b : x ∈ ignored p.length r := (Subgroup.mem_map_iff_mem (motion_injective p)).mp a
  exact b c

end LeanK6.Divisibility.Ordered
end

