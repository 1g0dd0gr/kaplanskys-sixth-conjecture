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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoGauge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Straight line interpolation inside the ordered sheet, and homotopies
inside its (typically nonconvex) image downstairs. -/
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


def lerp (hx : x ∈ area c) (hy : y ∈ area c) (t : I) : Conf m :=
  ⟨(1-t.val) • x.val + t.val • y.val,raw_conf c
    (convex c hx hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _))⟩

theorem lerp_mem (hx : x ∈ area c) (hy : y ∈ area c) (t : I) :
    lerp hx hy t ∈ area c :=
  convex c hx hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

@[simp] theorem lerp_zero (hx : x ∈ area c) (hy : y ∈ area c) :
    lerp hx hy 0 = x := Subtype.ext (by simp [lerp])

@[simp] theorem lerp_one (hx : x ∈ area c) (hy : y ∈ area c) :
    lerp hx hy 1 = y := Subtype.ext (by simp [lerp])

theorem lerp_same (hx : x ∈ area c) (hy : y ∈ area c) (he : y = x) (t : I) :
    lerp hx hy t = x := by
  subst y
  exact Subtype.ext (Convex.combo_self (sub_add_cancel 1 t.val) x.val)

theorem permute_lerp (hx : x ∈ area c) (hy : y ∈ area c)
    (g : Perm m) (hx' : permute g x ∈ area d) (hy' : permute g y ∈ area d) (t : I) :
    permute g (lerp hx hy t) = lerp hx' hy' t := rfl

def chord (hx : x ∈ area c) (hy : y ∈ area c) : Path (q x) (q y) where
  toFun t := q (lerp hx hy t)
  source' := congrArg q (lerp_zero hx hy)
  target' := congrArg q (lerp_one hx hy)
  continuous_toFun := by
    apply (full m).cont.comp
    apply Continuous.subtype_mk
    fun_prop

theorem chord_inside (hx : x ∈ area c) (hy : y ∈ area c) :
    range (chord hx hy) ⊆ U c :=
  range_subset_iff.mpr (fun t => ⟨_,lerp_mem hx hy t,rfl⟩)

theorem chord_both (hx : x ∈ area c) (hy : y ∈ area c)
    (g : Perm m) (hx' : permute g x ∈ area d) (hy' : permute g y ∈ area d) :
    range (chord hx hy) ⊆ U d :=
  range_subset_iff.mpr (fun t => ⟨_,lerp_mem hx' hy' t,q_permute g (lerp hx hy t)⟩)

theorem accessible (c : Sheet m) (u : Points m) (hu : u ∈ U c) :
    JoinedIn (U c) (q (origin m)) u := by
  obtain ⟨x,hx,rfl⟩ := hu
  exact ⟨_,range_subset_iff.mp (chord_inside (origin_mem c) hx)⟩

def interior {a b : Path u v} (ha : range a ⊆ U c) (hb : range b ⊆ U c) :
    a.Homotopy b where
  toFun t := q (lerp (picked (ha (mem_range_self t.2))).1
    (picked (hb (mem_range_self t.2))).1 t.1)
  map_zero_left t := by
    dsimp
    rw [lerp_zero]
    exact (picked (ha (mem_range_self t))).2
  map_one_left t := by
    dsimp
    rw [lerp_one]
    exact (picked (hb (mem_range_self t))).2
  prop' t s hs := by
    have h : b s = a s := by
      rcases hs with h|h
      · rw [h,b.source,a.source]
      · rw [mem_singleton_iff.mp h,b.target,a.target]
    exact (congrArg q (lerp_same _ _ (congrArg (pick c) h) t)).trans
      (picked (ha (mem_range_self s))).2
  continuous_toFun := by
    have ca : Continuous (fun t => pick c (a t)) :=
      continuous_iff_continuousAt.mpr (fun t =>
        (pick_cont (ha (mem_range_self t))).comp a.continuous.continuousAt)
    have cb : Continuous (fun t => pick c (b t)) :=
      continuous_iff_continuousAt.mpr (fun t =>
        (pick_cont (hb (mem_range_self t))).comp b.continuous.continuousAt)
    refine (full m).cont.comp (Continuous.subtype_mk ?_ _)
    exact (continuous_const.sub continuous_fst.subtype_val).smul
      (continuous_subtype_val.comp (ca.comp continuous_snd)) |>.add
      (continuous_fst.subtype_val.smul (continuous_subtype_val.comp (cb.comp continuous_snd)))

end Sheet
end LeanK6.PeriodMaps.Sphere.Geo
