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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoBridge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Endpoint of a lifted change of sheet. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}
open Filter Atlas
open scoped unitInterval
namespace Sheet
variable {c d e : Sheet m} {x y z : Conf m} {u v : Points m}


def start (hx : x ∈ area c) : Path (origin m) x where
  toFun := lerp (origin_mem c) hx
  source' := lerp_zero (origin_mem c) hx
  target' := lerp_one (origin_mem c) hx
  continuous_toFun := by apply Continuous.subtype_mk;fun_prop

theorem tracked (hx : x ∈ area c) (g : Perm m) (hy : permute g x ∈ area d) :
    (full m).track (origin m) (bridge (down hx) (down' g hy)) = g := by
  let b : Path (q (origin m)) (q x) :=
    (chord (origin_mem d) hy).cast rfl (q_permute g x).symm
  have hb : range b ⊆ U d := chord_inside _ _
  rw [bridge_eq _ _ (chord_inside (origin_mem c) hx) hb,map_inv]
  apply inv_eq_iff_eq_inv.mpr
  apply ((full m).track_iff (origin m) _ g⁻¹).mpr
  have he : x = permute g⁻¹ (permute g x) := by
    rw [← permute_mul,mul_inv_cancel,permute_one]
  let back : Path x (permute g⁻¹ (origin m)) :=
    ((start hy).symm.map (permute g⁻¹).continuous).cast he rfl
  refine ⟨(start hx).trans back,?_⟩
  intro t
  rw [Path.trans_apply,Path.trans_apply]
  split
  · rfl
  · exact q_permute g⁻¹ _

theorem read_down (hx : x ∈ area c) (g : Perm m) (hy : permute g x ∈ area d) :
    read m (bridge (down hx) (down' g hy)) =
      positive (rank x) * (positive (rank (permute g x)))⁻¹ := by
  have e : gauge d (q x) = positive (rank (permute g x)) := by
    rw [← q_permute g x,gauge_q hy]
  rw [read_eq,gauge_q hx,e]

theorem relocate (hc : u ∈ U c) (hd : u ∈ U d)
    (hc' : v ∈ U c) (hd' : v ∈ U d) (h : u = v) :
    bridge hc hd = bridge hc' hd' := by subst v;rfl

end Sheet
end LeanK6.PeriodMaps.Sphere.Geo
