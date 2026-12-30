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

public import LeanK6.Rigidity.MotionOfMarks.MotionLevels

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6900
set_option synthInstance.maxHeartbeats 180000

namespace LeanK6.PeriodMaps.Sphere.Geo
open Filter Set Metric Topology
open scoped Classical OnePoint BigOperators Topology unitInterval
open LeanK6.PeriodMaps.Atlas PathClasses
open LeanK6.ColoredSpheres.Braid DiskBraids
open ColoredDisk ColoredDisk.FramedLifts
open Rotate Cluster

namespace Cluster.ExpansionData

section
variable {m : ℕ} {S : Finset (Fin m)} {x : Conf m}

def separatesAt (S : Finset (Fin m)) (x : Conf m) (c : ℂ) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, ‖x.val i - c‖ < ‖x.val j - c‖

def segmentCenter (c d : ℂ) (t : I) := (1 - t.val) • c + t.val • d

private theorem nearer {x y c d : ℂ} (e : ‖x-c‖ < ‖y-c‖) (h : ‖x-d‖ < ‖y-d‖) (t : I) :
    ‖x-segmentCenter c d t‖ < ‖y-segmentCenter c d t‖ := by
  have g : ‖y-segmentCenter c d t‖ ^ 2 - ‖x-segmentCenter c d t‖ ^ 2 =
      (1-t.val) * (‖y-c‖ ^ 2 - ‖x-c‖ ^ 2) + t.val * (‖y-d‖ ^ 2 - ‖x-d‖ ^ 2) := by
    simp only [segmentCenter,norm_sub_sq_real,inner_add_right,real_inner_smul_right]
    ring
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← sub_pos,g]
  have a := sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr e)
  have b := sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h)
  rcases t.property.1.eq_or_lt with l|l
  · rw [←l,sub_zero,one_mul,zero_mul,add_zero]
    exact a
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) a.le)
    (mul_pos l b)

theorem separatesAt.segment {c d : ℂ} (a : separatesAt S x c) (b : separatesAt S x d)
    (t : I) : separatesAt S x (segmentCenter c d t) :=
  fun i h j k => nearer (a i h j k) (b i h j k) t

theorem separatesAt.injective {c : ℂ} (a : separatesAt S x c) (u : Circle) :
    Function.Injective (coordinate S c u x) := by
  intro i j e
  have n : ‖x.val i - c‖ = ‖x.val j - c‖ := by
    rw [← coordinate_radius S c u x i, e, coordinate_radius]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · rw [coordinate,coordinate,ite_eq_left hi,ite_eq_left hj] at e
    exact x.property (sub_left_inj.mp (mul_left_cancel₀ u.coe_ne_zero (add_left_cancel e)))
  · exact False.elim ((a i hi j hj).ne n)
  · exact False.elim ((a j hj i hi).ne n.symm)
  · rw [coordinate,coordinate,ite_eq_right hi,ite_eq_right hj] at e
    exact x.property e

theorem center_motion {c d : ℂ} (a : separatesAt S x c) (b : separatesAt S x d)
    (p q : Path x x)
    (e : ∀ t, (p t).val = coordinate S c (positiveCircle t) x)
    (h : ∀ t, (q t).val = coordinate S d (positiveCircle t) x) :
    loop p = loop q := by
  apply PathClasses.hom
  refine {
    toFun := fun st => ⟨_,(a.segment b st.1).injective (positiveCircle st.2)⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    by_cases hi : i ∈ S
    · simp only [coordinate,ite_eq_left hi,segmentCenter]
      fun_prop
    · simp only [coordinate,ite_eq_right hi]
      exact continuous_const
  · intro t
    apply Subtype.ext
    change coordinate S (segmentCenter c d 0) (positiveCircle t) x = (p t).val
    rw [e]
    simp [segmentCenter]
  · intro t
    apply Subtype.ext
    change coordinate S (segmentCenter c d 1) (positiveCircle t) x = (q t).val
    rw [h]
    simp [segmentCenter]
  intro s t ht
  apply Subtype.ext
  change coordinate S (segmentCenter c d s) (positiveCircle t) x = (p t).val
  rw [e]
  have g : positiveCircle t = 1 := by
    rcases ht with rfl|rfl
    · exact positiveCircle.source
    · exact positiveCircle.target
  rw [g]
  funext i
  simp [coordinate]
end

end Cluster.ExpansionData

end LeanK6.PeriodMaps.Sphere.Geo
end
