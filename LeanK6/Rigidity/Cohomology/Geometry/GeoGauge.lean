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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoAtlas
public import LeanK6.Rigidity.Cohomology.Geometry.GeoModel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! A braid-valued locally constant cocycle. At an overlap, both lexicographic
orders change by the same length-additive factor on the right. -/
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

def gauge (c : Sheet m) (u : Points m) := positive (rank (pick c u))

theorem gauge_q {c : Sheet m} {x : Conf m} (hx : x ∈ area c) :
    gauge c (q x) = positive (rank x) := by rw [gauge,pick_q hx]

theorem ratio {c d : Sheet m} (u : Points m) (hc : u ∈ U c) (hd : u ∈ U d) :
    ∀ᶠ v in 𝓝 u, gauge c v * (gauge d v)⁻¹ = gauge c u * (gauge d u)⁻¹ := by
  obtain ⟨x,hx,rfl⟩ := hc
  obtain ⟨y,hy,eq⟩ := hd
  obtain ⟨σ,eqσ⟩ := ((full m).orbit x y).mp eq.symm
  change permute σ x = y at eqσ
  subst y
  apply through
  have hm := (permute σ).continuous.continuousAt (x:=x)
  have htraj : ∀ᶠ z in 𝓝 x, permute σ z ∈ area d :=
    hm.eventually ((open_area d).eventually_mem hy)
  filter_upwards [(open_area c).eventually_mem hx, htraj, eventually_inc hx,
    hm.eventually (eventually_inc hy)] with z hz hσ h₁ h₂
  have aux {w : Conf m} (h : permute σ w ∈ area d) :
      gauge d (q w) = positive (rank (permute σ w)) := by
    rw [← q_permute σ w,gauge_q h]
  have hchange : (rank (permute σ x))⁻¹ * rank (permute σ z) = (rank x)⁻¹ * rank z := by
    rw [rank_permute,rank_permute]
    group
  rw [gauge_q hx,gauge_q hz,aux hy,aux hσ,positive.extend h₁,positive.extend h₂,hchange]
  group

def atlas (m : ℕ) : Charts (Points m) (Disk m) (Sheet m) where
  U := U
  op := open_U
  cov := cov
  g := gauge
  trans c d x := ratio x

def read (m : ℕ) : Ordinary m →* Disk m := (atlas m).holonomy (q (origin m))

theorem leg {u : Points m} (p : Path (q (origin m)) u) {c : Sheet m}
    (hp : range p ⊆ U c) :
    (atlas m).T p = gauge c u := by
  rw [Charts.in_chart _ p c (range_subset_iff.mp hp),Charts.val]
  change (gauge c (q (origin m)))⁻¹ * gauge c u = gauge c u
  rw [gauge_q (origin_mem c),rank_origin,positive.one,inv_one,one_mul]

theorem read_bridge {u : Points m} (a b : Path (q (origin m)) u) {c d : Sheet m}
    (ha : range a ⊆ U c) (hb : range b ⊆ U d) :
    read m (PathClasses.loop (a.trans b.symm)) = gauge d u * (gauge c u)⁻¹ := by
  rw [read,Charts.holonomy_loop,Charts.read_trans,Charts.read_symm,leg a ha,leg b hb]
  group

end Sheet
end LeanK6.PeriodMaps.Sphere.Geo
