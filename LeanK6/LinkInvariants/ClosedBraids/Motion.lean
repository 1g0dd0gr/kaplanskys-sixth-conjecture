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
public import LeanK6.LinkInvariants.ClosedBraids.Ease

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanK6.Divisibility.SpatialBraid

open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo

variable {m : ℕ}

open LeanK6.PeriodMaps.Atlas DiskBraids Set
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Travel (g : Perm m) := Path (origin m) (permute g (origin m))

def projectLoop {g : Perm m} (b : Travel g) : Path (q (origin m)) (q (origin m)) :=
  (b.map (full m).cont).cast rfl (q_permute g _).symm

theorem projectLoop_apply {g : Perm m} (b : Travel g) (t : I) :
    projectLoop b t = q (b t) := rfl

structure Letter (m : ℕ) where
  edge : Edge m
  over : Bool

namespace Letter

def symbol (a : Letter m) : Disk m :=
  if a.over then gen m a.edge.i else (gen m a.edge.i)⁻¹

@[simp] theorem endpoint (a : Letter m) : positions m a.symbol = a.edge.s := by
  unfold symbol
  split <;> simp [edge_project]

open Sheet

def underPath (a : Edge m) : Travel a.s :=
  (depart (Sheet.up a.s)).trans
    (((depart (across a.s)).symm.map (permute a.s).continuous).cast
      (by rw [← permute_mul, a.s_mul_s, permute_one]) rfl)

def overPath (a : Edge m) : Travel a.s :=
  (depart (across a.s)).trans
    ((depart (Sheet.up a.s)).symm.map (permute a.s).continuous)

theorem underPath_class (a : Edge m) :
    PathClasses.loop (projectLoop (underPath a)) = (motion a.s)⁻¹ := by
  let b : Path (q (origin m)) (q (diagram a.s)) :=
    (downPath (across a.s)).cast rfl (q_permute a.s _).symm
  have hb : range b ⊆ U (horizontal m) := downInside _
  rw [motion, bridge_eq _ _ (downInside (Sheet.up a.s)) hb, inv_inv]
  apply congrArg PathClasses.loop
  apply Path.ext
  funext t
  rw [projectLoop_apply, underPath, Path.trans_apply, Path.trans_apply]
  split
  · rfl
  · exact q_permute a.s _

theorem overPath_class (a : Edge m) :
    PathClasses.loop (projectLoop (overPath a)) = motion a.s := by
  let b : Path (q (origin m)) (q (diagram a.s)) :=
    (downPath (across a.s)).cast rfl (q_permute a.s _).symm
  have hb : range b ⊆ U (horizontal m) := downInside _
  rw [motion, bridge_eq _ _ (downInside (Sheet.up a.s)) hb,
    ← PathClasses.symm, Path.trans_symm, Path.symm_symm]
  apply congrArg PathClasses.loop
  apply Path.ext
  funext t
  rw [projectLoop_apply, overPath, Path.trans_apply, Path.trans_apply]
  split
  · rfl
  · exact q_permute a.s _

def travel (a : Letter m) : Travel a.edge.s :=
  if a.over then overPath a.edge else underPath a.edge

theorem read_travel (a : Letter m) :
    read m (PathClasses.loop (projectLoop a.travel)) = a.symbol := by
  unfold travel symbol
  split
  · rw [overPath_class, motion_read, positive.edge]
  · rw [underPath_class, map_inv, motion_read, positive.edge]

end Letter

def product : List (Letter m) → Disk m
  | [] => 1
  | a :: w => product w * a.symbol

theorem product_append (v w : List (Letter m)) : product (v ++ w) = product w * product v := by
  induction v with
  | nil => simp [product]
  | cons a v ih => rw [List.cons_append, product, ih, product, mul_assoc]

def endsAt (w : List (Letter m)) : Perm m := positions m (product w)

@[simp] theorem endsAt_nil : endsAt ([] : List (Letter m)) = 1 := by
  simp [endsAt, product]

@[simp] theorem endsAt_cons (a : Letter m) (w : List (Letter m)) :
    endsAt (a :: w) = endsAt w * a.edge.s := by
  simp [endsAt, product]

def scan : (w : List (Letter m)) → Travel (endsAt w)
  | [] => (Path.refl _).cast rfl (by rw [endsAt_nil, permute_one])
  | a :: w => a.travel.trans (((scan w).map (permute a.edge.s).continuous).cast
      rfl (by rw [endsAt_cons, permute_mul]))

theorem scan_nil (t : I) : scan ([] : List (Letter m)) t = origin m := rfl

theorem scan_head (a : Letter m) (w : List (Letter m)) (t : I) :
    scan (a :: w) (Charts.firstHalf t) = a.travel t := by
  rw [scan, Charts.left_eval]

theorem scan_tail (a : Letter m) (w : List (Letter m)) (t : I) :
    scan (a :: w) (Charts.lastHalf t) = permute a.edge.s (scan w t) := by
  rw [scan, Charts.right_eval]
  rfl

theorem projectLoop_scan_cons (a : Letter m) (w : List (Letter m)) :
    projectLoop (scan (a :: w)) = (projectLoop a.travel).trans (projectLoop (scan w)) := by
  apply Path.ext
  funext t
  rw [projectLoop_apply, scan, Path.trans_apply, Path.trans_apply]
  split
  · rfl
  · exact q_permute a.edge.s _

theorem read_scan (w : List (Letter m)) :
    Sheet.read m (PathClasses.loop (projectLoop (scan w))) = product w := by
  induction w with
  | nil =>
    have e : projectLoop (scan ([] : List (Letter m))) = Path.refl _ := Path.ext rfl
    rw [e, PathClasses.refl, map_one, product]
  | cons a w ih =>
    rw [projectLoop_scan_cons, PathClasses.trans, map_mul, ih, Letter.read_travel, product]

theorem track_scan (w : List (Letter m)) :
    (full m).track (origin m) (PathClasses.loop (projectLoop (scan w))) = endsAt w := by
  rw [← Sheet.read_track, read_scan, endsAt]

end LeanK6.Divisibility.SpatialBraid
end

