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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoPositive

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}


theorem exchange_entry {α : Type*} (i j : ℕ) (p : List α) (hi : i+1 < p.length) :
    (exchange i p)[j]? = p[if j = i then i+1 else if j = i+1 then i else j]? := by
  induction i generalizing j p with
  | zero =>
    match p with
    | [] | [_] => simp at hi
    | _::_::_ =>
      match j with
      | 0 | 1 | _+2 => rfl
  | succ i ih =>
    cases p with
    | nil => simp at hi
    | cons x p =>
      cases j with
      | zero => rfl
      | succ j =>
        rw [List.length_cons] at hi
        rw [exchange,List.getElem?_cons_succ,ih j p (by omega)]
        split_ifs <;> first | rfl | omega

theorem edge_project (a : Edge m) : positions m (gen m a.i) = a.s := by
  apply Equiv.Perm.ext
  intro j
  let p := List.finRange m
  have h : shuffle m (gen m a.i)⁻¹ p = exchange a.i p := by
    rw [map_inv,shuffle_gen]
    exact ite_eq_left (List.length_finRange (n:=m))
  have hi : (exchange a.i p)[j.val]? = p[(a.s j).val]? := by
    rw [exchange_entry _ _ _ (by simpa [p] using a.bound)]
    congr 1
    unfold Edge.s
    rw [Equiv.swap_apply_def]
    simp only [Fin.ext_iff,Edge.l,Edge.r]
    split_ifs <;> rfl
  rw [← h,List.getElem?_eq_getElem (by rw [shuffle_length]; simpa [p] using j.isLt),
    List.getElem?_eq_getElem (by simpa [p] using (a.s j).isLt)] at hi
  change strand (gen m a.i) j = a.s j
  exact (Option.some.inj hi).trans (by simp [p])

@[simp] theorem positions_positive (σ : Perm m) : positions m (positive σ) = σ := by
  induction hlen : (inversions σ).card using Nat.strong_induction_on generalizing σ with
  | ind n ih =>
    subst n
    by_cases hd : ∃ a, desc σ a
    · obtain ⟨a,ha⟩ := hd
      rw [positive.rule _ a ha,map_mul,edge_project,ih _ (drop _ _ ha) _ rfl,
        mul_assoc,a.s_mul_s,mul_one]
    · rw [no_desc _ hd,positive.one,map_one]

end LeanK6.PeriodMaps.Sphere.Geo
