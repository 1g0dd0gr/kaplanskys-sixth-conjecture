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

public import LeanK6.Rigidity.SphereComparisons.SeamDoubleGauge
public import LeanK6.Rigidity.SphereComparisons.Framed
public import LeanK6.Rigidity.Cohomology.Sphere.Fiber

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 145000
set_option maxRecDepth 5200

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

open LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators LeanK6.GroundField
open Atlas Atlas.PathClasses Geo.Latitude Geo.Petal RealCuts
open ColoredDisk ColoredDisk.FramedLifts

variable {k J : Type*} [Field k] [CharZero k] [Ring J] [HopfAlgebra k J]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (e : J ≃ₐ[k] SplitAlg k d) (T : Crossing k J)
  (hs : Function.Involutive (HopfAlgebra.antipode k (A:=J)))

local notation "C" => diagonal e
local notation "B" => Crossing.doubled T hs

variable (p : List (Fin n)) (h : 3 ≤ p.length)
  (y : Special.SL (Fin p.length))

omit [CharZero k] [∀ i, NeZero (d i)] in
theorem seam_double_rotate (b : DiskBraids.colored p)
    (hb : b.val = (twist p.length 0 p.length)⁻¹) :
    artinOf C B p b = 1 := by
  have h : DiskBraids.full p * b = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_mul,hb]
    exact mul_inv_cancel _
  have a := congrArg (artinOf C B p) h
  rwa [map_mul,seam_double_full,one_mul,map_one] at a

include h in
theorem seam_double_pole (b : DiskBraids.colored p) (g : Disk p.length)
    (hb : b.val = g * (twist p.length 0 (p.length-1))⁻¹ * g⁻¹ * twist p.length 0 p.length) :
    artinOf C B p b = 1 := by
  have w : basedTwist p g⁻¹ 0 (p.length-1) * b = DiskBraids.full p := by
    apply Subtype.ext
    rw [Subgroup.coe_mul,hb]
    simp only [basedTwist,inv_inv,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]
    rfl
  have a := congrArg (artinOf C B p) w
  rwa [map_mul,seam_double_prefix e T hs p g (by omega),one_mul,seam_double_full] at a

theorem seam_double_sphere_kernel :
    (framedSpherePush p h y).ker ≤ (doubleFramed e T hs p).ker := by
  let K := (doubleFramed e T hs p).ker
  let q := QuotientGroup.mk' K
  obtain ⟨stem⟩ := access_pole (p.length-3)
  obtain ⟨r,pos,far⟩ := chosenRadii (p.length-3)
  have hq (g : FramedLifts.Γ p) : q g = 1 ↔ g ∈ K := QuotientGroup.eq_one_iff g
  suffices ker : (framedSpherePush p h y).ker ≤ q.ker from
    fun g hg => (hq g).mp (MonoidHom.mem_ker.mp (ker hg))
  refine framedSpherePush_ker_le_of_generators p h y q stem r pos
    (fun i j ne => (show r i < 2*r i by linarith [pos i]).trans (far i j ne)) ?_ ?_
  · intro i
    obtain ⟨b,z,g,j,H,_,hb,_⟩ := gaugeToFramed_pole_decomp p h stem r pos far i
    rw [H]
    apply (hq _).mpr
    apply MonoidHom.mem_ker.mpr
    rw [doubleFramed,MonoidHom.comp_apply,map_mul,forget_braid,forget_wind,mul_one]
    exact seam_double_pole e T hs p h b g hb
  · obtain ⟨b,z,H,hb,_⟩ := gaugeToFramed_rigid_decomp p h
    rw [H]
    apply (hq _).mpr
    apply MonoidHom.mem_ker.mpr
    rw [doubleFramed,MonoidHom.comp_apply,map_mul,forget_braid,forget_wind,mul_one]
    exact seam_double_rotate e T hs p b hb

theorem seam_double_relations {r : ℕ}
    (hr : T.curl ^ r = 1)
    (p : List (Fin n)) (h : 3 ≤ p.length) (y : Special.SL (Fin p.length))
    (R : FundamentalGroup (SphereSpace p h) (sphereBase p h y) →* Module.End k (invSpace (Label.act (doubleWord e p))))
    (read : ∀ g : FramedLifts.Γ p, R (framedSpherePush p h y g) = doubleFramed e T hs p g) :
    relations p r (framedSpherePush p h y) ≤ R.ker := by
  refine through_relations p (framedSpherePush p h y) R (fun _ => (1 : kˣ)) (artinOf C B p)
    ?_ r (fun _ => one_pow _) (seam_double_artin e T hs hr p)
  intro g
  rw [read,doubleFramed_phase]

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart

end
