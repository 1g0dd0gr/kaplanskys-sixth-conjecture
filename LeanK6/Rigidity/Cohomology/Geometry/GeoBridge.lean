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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoPath

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Based change of sheet. The inverse convention compensates for
the right-to-left multiplication in the native fundamental group. -/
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
namespace Sheet
variable {c d e : Sheet m} {x y z : Conf m} {u v : Points m}


def route (hu : u ∈ U c) : Path (q (origin m)) u := (accessible c u hu).choose

theorem inside (hu : u ∈ U c) : range (route hu) ⊆ U c :=
  range_subset_iff.mpr (accessible c u hu).choose_spec

def bridge (hu : u ∈ U c) (hv : u ∈ U d) : Ordinary m :=
  (PathClasses.loop ((route hu).trans (route hv).symm))⁻¹

theorem bridge_eq (hu : u ∈ U c) (hv : u ∈ U d)
    {a b : Path (q (origin m)) u} (ha : range a ⊆ U c) (hb : range b ⊆ U d) :
    bridge hu hv = (PathClasses.loop (a.trans b.symm))⁻¹ := by
  unfold bridge
  exact congrArg Inv.inv (PathClasses.hom ((interior (inside hu) ha).hcomp
    (interior (inside hv) hb).symm₂))

theorem read_eq (hu : u ∈ U c) (hv : u ∈ U d) :
    read m (bridge hu hv) = gauge c u * (gauge d u)⁻¹ := by
  rw [bridge,map_inv,read_bridge _ _ (inside hu) (inside hv)]
  group

theorem bridge_mul (hc : u ∈ U c) (hd : u ∈ U d) (he : u ∈ U e) :
    bridge hc hd * bridge hd he = bridge hc he := by
  let p := Path.refl u
  have h : range p ⊆ U d := by simpa [p]
  have h' : range p ⊆ U c := by simpa [p]
  have a := inside hc
  have ha : range ((route hc).trans p) ⊆ U c := by
    rw [Path.trans_range]
    exact union_subset a h'
  have hb : range ((route hd).trans p) ⊆ U d := by
    rw [Path.trans_range]
    exact union_subset (inside hd) h
  have hj : range ((route hc).trans (p.trans p)) ⊆ U c := by
    rw [Path.trans_range,Path.trans_range]
    exact union_subset a (union_subset h' h')
  rw [bridge_eq hc hd ha (inside hd),bridge_eq hd he hb (inside he),
    bridge_eq hc he hj (inside he),PathClasses.window_join _ _ (route hd),mul_inv_rev]

@[simp] theorem bridge_one (hc : u ∈ U c) : bridge hc hc = 1 :=
  mul_left_cancel (show bridge hc hc * bridge hc hc = bridge hc hc * 1 from
    (bridge_mul hc hc hc).trans (mul_one _).symm)

theorem slide (hc : u ∈ U c) (hd : u ∈ U d) (hc' : v ∈ U c) (hd' : v ∈ U d)
    (p : Path u v) (hp : range p ⊆ U c) (hq : range p ⊆ U d) :
    bridge hc hd = bridge hc' hd' := by
  have ha : range ((route hc).trans p) ⊆ U c := by
    rw [Path.trans_range];exact union_subset (inside hc) hp
  have hb : range ((route hd).trans p) ⊆ U d := by
    rw [Path.trans_range];exact union_subset (inside hd) hq
  rw [bridge_eq hc' hd' ha hb,bridge,PathClasses.cancel _ _ p]

theorem down (hx : x ∈ area c) : q x ∈ U c := ⟨x,hx,rfl⟩

theorem down' (g : Perm m) (hx : permute g x ∈ area c) : q x ∈ U c :=
  ⟨_,hx,q_permute g _⟩

theorem shift (hx : x ∈ area c) (hy : y ∈ area c)
    (g : Perm m) (hx' : permute g x ∈ area d) (hy' : permute g y ∈ area d) :
    bridge (down hx) (down' g hx') = bridge (down hy) (down' g hy') :=
  slide _ _ _ _ (chord hx hy) (chord_inside _ _) (chord_both hx hy g hx' hy')

theorem aligned (hx : x ∈ area c) (hy : x ∈ area d) :
    bridge (down hx) (down hy) = 1 := by
  have ha := chord_inside (origin_mem c) hx
  have hb := chord_both (origin_mem c) hx 1 (origin_mem d) hy
  rw [bridge_eq _ _ ha hb,← PathClasses.hom (Path.Homotopy.reflTransSymm _),PathClasses.refl,inv_one]

theorem all (H : Subgroup (Ordinary m))
    (h : ∀ (c d : Sheet m) {u : Points m} (hc : u ∈ U c) (hd : u ∈ U d),
      bridge hc hd ∈ H) : H = ⊤ := by
  apply PathClasses.all_paths U open_U cov accessible
  intro c d u a b ha hb
  have t := h c d (ha a.target_mem_range) (hb b.target_mem_range)
  rwa [bridge_eq _ _ ha hb,Subgroup.inv_mem_iff] at t

end Sheet
end LeanK6.PeriodMaps.Sphere.Geo
