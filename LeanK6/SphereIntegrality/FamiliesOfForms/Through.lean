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
public import LeanK6.SphereIntegrality.FamiliesOfForms.Obstacles

@[expose] public section
noncomputable section
namespace SphereIntegrality
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 6200
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Tilt
open Metric Set Module ComplexAnalysis
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace FormFamily
variable {A : FormFamily E} {x y p : E}

namespace Data
namespace Cylinder
variable {D : Data A} {Z : D.Cylinder p} {R : Axes} {a b c d ε : ℝ} {z : ℂ}

def patch (Z : D.Cylinder p) (R : Axes) (x : E) : FieldValues ℂ E := fun t =>
  if Z.reaches R (2*Z.r) (x,t) then Z.side R (2*Z.r) (x,t) else Z.side R (-(2*Z.r)) (x,t)

theorem both_sides (k : |c| ≤ 2*Z.r)
    (n : Z.reaches R (-(2*Z.r)) (R.mark x a c))
    (m : Z.reaches R (2*Z.r) (R.mark x a c)) : Z.crosses R x a := by
  rw [reaches,R.proj_mark,R.seg,uIcc_of_le (abs_le.mp k).1] at n
  rw [reaches,R.proj_mark,R.seg,uIcc_of_ge (abs_le.mp k).2] at m
  rw [crosses,R.seg]
  rintro _ ⟨t,d,rfl⟩
  have e := abs_le.mp (Z.in_column.mp d)
  rcases le_total t c with l|l
  · exact n (mem_image_of_mem _ (show t ∈ Icc _ _ from ⟨e.1,l⟩))
  exact m (mem_image_of_mem _ (show t ∈ Icc _ _ from ⟨l,e.2⟩))

theorem blocked (h : x ∈ ball p Z.δ) (u : |a| ≤ 2*Z.r) (v : |b| = 2*Z.r)
    (k : |c| ≤ 2*Z.r) (n : ¬Z.reaches R b (R.mark x a c)) :
    ∃ t ∈ uIcc b c, R.atXY a t ∈ Z.obstacles x := by
  rw [reaches,R.proj_mark,R.seg] at n
  by_contra! m
  apply n
  rintro _ ⟨t,d,rfl⟩
  exact (at_iff h (box R u (column_abs d v.le k))).mpr (m t d)

namespace Routed
variable (h : Z.Routed R x)
include h

theorem exists_side (u : ‖z‖ < 2*Z.r) (n : z ∉ Z.obstacles x) :
    ∃ b, |b| = 2*Z.r ∧ Z.reaches R b (x,z) := by
  have a := (R.xb z).trans u.le
  have b := (R.yb z).trans u.le
  have e : R.mark x (R.X z) (R.Y z) = (x,z) := by rw [Axes.mark,R.ab]
  by_cases m : Z.reaches R (2*Z.r) (x,z)
  · exact ⟨_,Z.height,m⟩
  refine ⟨_,Z.neg_height,?_⟩
  rw [← e] at m ⊢
  by_contra l
  obtain ⟨w,r,t⟩ := blocked h.inside a Z.height b m
  obtain ⟨v,j,p⟩ := blocked h.inside a Z.neg_height b l
  rw [uIcc_of_ge (abs_le.mp b).2] at r
  rw [uIcc_of_le (abs_le.mp b).1] at j
  have f := h.separated t p (by simp)
  have g : w = v := by simpa using congrArg R.Y f
  have d : w = R.Y z := le_antisymm (g.trans_le j.2) r.1
  rw [d,R.ab] at t
  exact n t

variable [FiniteDimensional ℂ E]

theorem through (u : ‖z‖ < 2*Z.r) (v : |b| = 2*Z.r) (k : Z.reaches R b (x,z))
    {w : FormSpace E} (j : w ∈ A.support (Z.q (x,z))) :
    Z.patch R x z w = Z.side R b (x,z) w := by
  have a := (R.xb z).trans_lt u
  have d := (R.yb z).trans u.le
  have eq : R.mark x (R.X z) (R.Y z) = (x,z) := by rw [Axes.mark,R.ab]
  have t (f : Z.reaches R (2*Z.r) (x,z)) (g : Z.reaches R (-(2*Z.r)) (x,z)) :
      Z.side R (2*Z.r) (x,z) w = Z.side R (-(2*Z.r)) (x,z) w := by
    rw [← eq] at f g j ⊢
    have e := both_sides d g f
    exact side_match e (h.clear _ a e) d j
  rw [patch]
  rcases (abs_eq Z.pos.le).mp v with rfl|rfl
  · rw [ite_eq_left k]
  split
  next m => exact t m k
  rfl

theorem limit (u : ‖z‖ < 2*Z.r) (n : z ∉ Z.obstacles x) :
    Limited A (Z.q ∘ central x) (Z.patch R x) z (Z.C*(5*Z.r)+Z.M*(4*Z.r)) := by
  obtain ⟨b,v,k⟩ := h.exists_side u n
  intro w j
  rw [h.through u v k j]
  have a := (R.xb z).trans u.le
  have d := (R.yb z).trans u.le
  have eq : R.mark x (R.X z) (R.Y z) = (x,z) := by rw [Axes.mark,R.ab]
  change w ∈ A.support (Z.q (x,z)) at j
  rw [← eq] at k j ⊢
  exact side_limit k h.inside a v d w j

theorem potential (u : ‖z‖ < 2*Z.r) (n : z ∉ Z.obstacles x) :
    PotentialAt A (Z.q ∘ central x) (Z.patch R x) z := by
  obtain ⟨b,v,k⟩ := h.exists_side u n
  have a := (R.xb z).trans u.le
  have eq : R.mark x (R.X z) (R.Y z) = (x,z) := by rw [Axes.mark,R.ab]
  have t : D.Aligned Z.q (Z.side R b) (x,z) := by
    rw [← eq] at k ⊢
    exact side_at k h.inside a v
  apply (pull_value t.1 (central_hol x z) t.2).congr
  filter_upwards [(central_hol x z).cont.eventually (open_reaches k),
    continuous_norm.continuousAt.eventually (gt_mem_nhds u)] with y m l w p
  exact h.through l v m p

theorem patch_rim (l : Z.r ≤ ‖z‖) (u : ‖z‖ < 2*Z.r) {w : FormSpace E}
    (j : w ∈ A.support (Z.q (x,z))) : Z.patch R x z w = Z.H (x,z) w := by
  have a := (R.xb z).trans u.le
  have d := (R.yb z).trans u.le
  obtain ⟨b,v,k⟩ : ∃ b, |b| = 2*Z.r ∧ R.Y z * b ≥ 0 := by
    rcases le_total 0 (R.Y z) with t|t
    · exact ⟨_,Z.height,mul_nonneg t Z.pos.le⟩
    exact ⟨_,Z.neg_height,mul_nonneg_of_nonpos_of_nonpos t (neg_nonpos.mpr Z.pos.le)⟩
  have r := rim_side (R := R) h.inside a v d k (by rw [R.ab]; exact l)
  simp only [Axes.mark,R.ab] at r
  have e : Z.reaches R b (x,z) := fun _ m => (r _ m).1
  rw [h.through u v e j]
  exact carry_eq e (fun _ m => (r _ m).2) j

end Routed
end Cylinder
end Data
end FormFamily

end Tilt
end SphereIntegrality
end
