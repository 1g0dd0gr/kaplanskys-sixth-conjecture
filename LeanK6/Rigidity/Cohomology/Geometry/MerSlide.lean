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

public import LeanK6.Rigidity.Cohomology.Geometry.GeoIdentification
public import LeanK6.ColoredSpheres.RibbonOperators.Turns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! The two directed cyclic rearrangements obtained by taking an
endpoint strand across a consecutive block. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo
open Set Topology
set_option maxHeartbeats 460000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {m : ℕ}
namespace PointCollisions
variable {l t : ℕ}


theorem over_num (h : l+t < m) (i : Fin m) :
    ((positions m (over m l t)) i).val =
      if i.val = l then l+t else if l < i.val ∧ i.val ≤ l+t then i.val-1 else i.val := by
  induction t generalizing l i with
  | zero =>
    rw [over,map_one,Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ t ih =>
    let a : Edge m := ⟨l,by omega⟩
    rw [over,map_mul,edge_project a,Equiv.Perm.mul_apply,ih (by omega)]
    have hl : a.l.val = l := rfl
    have hr : a.r.val = l+1 := rfl
    unfold Edge.s
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega

theorem under_inv (h : l+t < m) :
    positions m (under m l t) = (positions m (over m l t))⁻¹ := by
  induction t generalizing l with
  | zero => simp [under,over]
  | succ t ih =>
    let a : Edge m := ⟨l,by omega⟩
    rw [under,over,map_mul,map_mul,ih (by omega),mul_inv_rev,edge_project a,a.inv_s]

theorem under_num (h : l+t < m) (i : Fin m) :
    ((positions m (under m l t)) i).val =
      if i.val = l+t then l else if l ≤ i.val ∧ i.val < l+t then i.val+1 else i.val := by
  have he := over_num h (positions m (under m l t) i)
  rw [under_inv h,permutation_apply_inv] at he
  rw [under_inv h]
  split_ifs at * <;> omega

theorem left_ascend (g : Perm m) (a : Edge m) (h : g.symm a.l < g.symm a.r) :
    positive (a.s*g) = gen m a.i * positive g := by
  have hs : inversions a.s ⊆ inversions (a.s*g) := by
    intro p hp
    obtain ⟨hl,hr⟩ := (mem_invset _ _).mp hp
    rcases a.opposite hr with hh | ⟨e,f⟩
    · exact (hl.not_ge hh.le).elim
    refine (mem_invset _ _).mpr ⟨hl,?_⟩
    change g.symm (a.s p.2) < g.symm (a.s p.1)
    rw [e,f,a.s_l,a.s_r]; exact h
  rw [positive.extend hs,inv_mul_cancel_left,positive.edge]

theorem positive_over (h : l+t < m) :
    positive (positions m (over m l t)) = over m l t := by
  induction t generalizing l with
  | zero => rw [over,map_one,positive.one]
  | succ t ih =>
    let a : Edge m := ⟨l,by omega⟩
    have hh : l+1+t < m := by omega
    have h₁ : (positions m (over m (l+1) t)) a.l < (positions m (over m (l+1) t)) a.r := by
      rw [Fin.lt_def,over_num hh,over_num hh]
      have hl : a.l.val = l := rfl
      have hr : a.r.val = l+1 := rfl
      split_ifs <;> omega
    rw [over,map_mul,edge_project a,positive.ascend h₁,ih hh]

theorem positive_under (h : l+t < m) :
    positive (positions m (under m l t)) = under m l t := by
  induction t generalizing l with
  | zero => rw [under,map_one,positive.one]
  | succ t ih =>
    let a : Edge m := ⟨l,by omega⟩
    have hh : l+1+t < m := by omega
    have h₁ : (positions m (under m (l+1) t)).symm a.l <
        (positions m (under m (l+1) t)).symm a.r := by
      rw [under_inv hh]
      change (positions m (over m (l+1) t)) a.l < (positions m (over m (l+1) t)) a.r
      rw [Fin.lt_def,over_num hh,over_num hh]
      have hl : a.l.val = l := rfl
      have hr : a.r.val = l+1 := rfl
      split_ifs <;> omega
    rw [under,map_mul,edge_project a,left_ascend _ _ h₁,ih hh]

end PointCollisions
end LeanK6.PeriodMaps.Sphere.Geo
