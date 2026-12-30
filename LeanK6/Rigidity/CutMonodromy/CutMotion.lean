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

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
open Filter Set Metric Topology
open scoped Classical BigOperators Topology unitInterval
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids DiskBraids.Cable
open ColoredDisk ColoredDisk.FramedLifts Geo.Latitude
open LocalSystems.Arithmetic.Curve

structure LabeledCut (n : ℕ) where
  c : Disk n
  a : ℕ
  t : ℕ
  upper : a + t ≤ n

namespace LabeledCut
variable {n : ℕ} (A : LabeledCut n)

def side : Finset (Fin n) := Finset.univ.filter fun i =>
  PointCollisions.inside A.a A.t ((positions n A.c).symm i)

theorem mem (i : Fin n) : i ∈ A.side ↔
    A.a ≤ ((positions n A.c).symm i).val ∧ ((positions n A.c).symm i).val < A.a + A.t :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem card : A.side.card = A.t := by
  have b := A.upper
  refine Eq.trans ?_ (Finset.card_fin _)
  symm
  apply Finset.card_bij (fun i _ => positions n A.c ⟨A.a + i.val,by omega⟩)
  · intro i _
    rw [mem,Equiv.symm_apply_apply]
    change A.a ≤ A.a + i.val ∧ A.a + i.val < A.a + A.t
    omega
  · intro i _ j _ h
    have e := congrArg Fin.val ((positions n A.c).injective h)
    change A.a + i.val = A.a + j.val at e
    exact Fin.ext (Nat.add_left_cancel e)
  · intro i hi
    rw [mem] at hi
    refine ⟨⟨((positions n A.c).symm i).val - A.a,by omega⟩, Finset.mem_univ _, ?_⟩
    rw [← Equiv.eq_symm_apply]
    apply Fin.ext
    exact Nat.add_sub_of_le hi.1

def motion : Motion n := conjMotion A.c (geoMotion n A.a (A.a+A.t))

theorem strands : A.motion.1.val = A.c * twist n A.a A.t * A.c⁻¹ := by
  change A.c * twist n A.a (A.a + A.t - A.a) * A.c⁻¹ = _
  rw [Nat.add_sub_cancel_left]

theorem frames (i : Fin n) :
    A.motion.2 i = if i ∈ A.side then Multiplicative.ofAdd (-1) else 1 := by
  simp only [mem]
  rfl

theorem side_eq_of_motion {B : LabeledCut n} (e : A.motion = B.motion) : A.side = B.side := by
  ext i
  have h := congrArg (fun x : Motion n => (x.2 i).toAdd) e
  change (A.motion.2 i).toAdd = (B.motion.2 i).toAdd at h
  rw [frames,frames] at h
  split_ifs at h <;> tauto

theorem one_step {t a : ℕ} (c : Disk n) (h : a+1+t ≤ n) :
    (mk c (a+1) t h).motion =
      (mk (c * (DiskBraids.over n a t)⁻¹) a t (by omega)).motion := by
  have u : a + t < n := by omega
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [strands,strands]
    have g : MulAut.conj (DiskBraids.over n a t) (twist n (a+1) t) = twist n a t := by
      apply LocalSystems.Arithmetic.Ordered.Cluster.move_twist
      intro j hj ht
      rw [MulAut.conj_apply,over_shift u hj ht,mul_inv_cancel_right]
    rw [MulAut.conj_apply] at g
    change c * twist n (a+1) t * c⁻¹ =
      (c * (DiskBraids.over n a t)⁻¹) * twist n a t * (c * (DiskBraids.over n a t)⁻¹)⁻¹
    rw [← g]
    group
  · funext i
    have move : (positions n (c * (DiskBraids.over n a t)⁻¹)).symm i =
        positions n (DiskBraids.over n a t) ((positions n c).symm i) := by
      rw [map_mul,map_inv,← Equiv.Perm.inv_def,mul_inv_rev,inv_inv]
      rfl
    have eq : i ∈ (mk c (a+1) t h).side ↔
        i ∈ (mk (c * (DiskBraids.over n a t)⁻¹) a t (by omega)).side := by
      simp only [mem,move,PointCollisions.over_num u]
      split_ifs <;> omega
    simp only [frames,eq]

def first (c : Disk n) (t : ℕ) (h : t ≤ n) : LabeledCut n := mk c 0 t (by omega)

theorem first_mem (c : Disk n) (t : ℕ) (h : t ≤ n) (i : Fin n) :
    i ∈ (first c t h).side ↔ ((positions n c).symm i).val < t := by
  rw [mem]
  simp only [first, Nat.zero_le,Nat.zero_add,true_and]

theorem first_motion (c : Disk n) (t : ℕ) (h : t ≤ n) :
    (first c t h).motion = conjMotion c (geoMotion n 0 t) := by
  simp only [motion,first,Nat.zero_add]

theorem width_le : A.t ≤ n := (Nat.le_add_left A.t A.a).trans A.upper

theorem straighten : ∃ c, A.motion = (first c A.t A.width_le).motion := by
  obtain ⟨c,a,t,h⟩ := A
  induction a generalizing c with
  | zero => exact ⟨c,rfl⟩
  | succ a ih =>
    obtain ⟨d,e⟩ := ih (c * (DiskBraids.over n a t)⁻¹) (by omega)
    exact ⟨d,(one_step c h).trans e⟩

end LabeledCut

end LeanK6.PeriodMaps.Sphere.Geo.SphericalChart
end
