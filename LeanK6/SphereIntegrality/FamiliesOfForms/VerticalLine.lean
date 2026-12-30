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
public import LeanK6.SphereIntegrality.FamiliesOfForms.Cylinder
public import LeanK6.SphereIntegrality.ComplexAnalysis.Swivel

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

abbrev q (Z : D.Cylinder p) := shift Z.v

def side (Z : D.Cylinder p) (R : Axes) (b : ℝ) := D.extend Z.q (R.project b) Z.H

def reaches (Z : D.Cylinder p) (R : Axes) (b : ℝ) (y : E × ℂ) :=
  segment ℝ (R.project b y) y ⊆ D.locus Z.q

def crosses (Z : D.Cylinder p) (R : Axes) (x : E) (a : ℝ) :=
  segment ℝ (R.mark x a (-(2*Z.r))) (R.mark x a (2*Z.r)) ⊆ D.locus Z.q

def agrees (Z : D.Cylinder p) (R : Axes) (x : E) (a : ℝ) (P : ℂ → Prop) :=
  ∀ w ∈ A.support (Z.q (R.mark x a 0)),
    P (Z.side R (2*Z.r) (R.mark x a 0) w - Z.side R (-(2*Z.r)) (R.mark x a 0) w)

def clear (Z : D.Cylinder p) (R : Axes) (x : E) (a : ℝ) :=
  Z.agrees R x a (· = 0)

theorem pos (Z : D.Cylinder p) : 0 < 2*Z.r := by have := Z.rp; positivity

theorem in_column (Z : D.Cylinder p) : b ∈ uIcc (-(2*Z.r)) (2*Z.r) ↔ |b| ≤ 2*Z.r := by
  rw [uIcc_of_le (by linarith [Z.rp]),mem_Icc,abs_le]

theorem column_abs {w : ℝ} (m : w ∈ uIcc b c) (hb : |b| ≤ 2*Z.r) (hc : |c| ≤ 2*Z.r) :
    |w| ≤ 2*Z.r := (Z.in_column).mp
  (uIcc_subset_uIcc (Z.in_column.mpr hb) (Z.in_column.mpr hc) m)

theorem box (R : Axes) (u : |a| ≤ 2*Z.r) (v : |b| ≤ 2*Z.r) : ‖R.atXY a b‖ ≤ 5*Z.r :=
  (R.upper _ _).trans (by linarith [Z.rp])

theorem endpoints (Z : D.Cylinder p) {t : ℝ} (n : |t| ≤ 2*Z.r) (k : |b| = 2*Z.r)
    (l : t*b ≥ 0) {w : ℝ} (m : w ∈ uIcc b t) : |t| ≤ |w| := by
  rcases (abs_eq (Z.pos.le)).mp k with rfl|rfl
  · have d : 0 ≤ t := nonneg_of_mul_nonneg_left l Z.pos
    have a := (mem_Icc.mp ((uIcc_of_ge (abs_le.mp n).2) ▸ m : w ∈ Icc t (2*Z.r))).1
    exact (abs_of_nonneg d).trans_le (a.trans (le_abs_self _))
  have d : t ≤ 0 := by nlinarith [Z.pos]
  have a := (mem_Icc.mp ((uIcc_of_le (abs_le.mp n).1) ▸ m : w ∈ Icc (-(2*Z.r)) t)).2
  exact (abs_of_nonpos d).trans_le ((neg_le_neg a).trans (neg_le_abs _))

theorem rim_side (h : x ∈ ball p Z.δ) (u : |a| ≤ 2*Z.r) (v : |b| = 2*Z.r)
    (l : |c| ≤ 2*Z.r) (m : c*b ≥ 0) (n : Z.r ≤ ‖R.atXY a c‖) :
    ∀ y ∈ segment ℝ (R.mark x a b) (R.mark x a c), D.Aligned Z.q Z.H y := by
  rw [R.seg]
  rintro _ ⟨w,d,rfl⟩
  exact (Z.rim x h _ (n.trans (R.mono a (Z.endpoints l v m d)))
    (box R u (column_abs d v.le l))).1.self_of_nhds

theorem top_bottom (m : Z.crosses R x a) (v : |b| = 2*Z.r) (l : |c| ≤ 2*Z.r) :
    Z.reaches R b (R.mark x a c) := by
  rw [reaches,R.proj_mark]
  exact (convex_segment ..).segment_subset (R.along (Z.in_column.mpr v.le))
    (R.along (Z.in_column.mpr l)) |>.trans m

theorem rim_endpoint (h : x ∈ ball p Z.δ) (R : Axes) (u : |a| ≤ 2*Z.r) (v : |b| = 2*Z.r) :
    (∀ᶠ y in 𝓝 (R.mark x a b), D.Aligned Z.q Z.H y) ∧
      Limited A Z.q Z.H (R.mark x a b) (Z.C*(5*Z.r)) :=
  Z.rim x h _ ((show Z.r ≤ |b| by rw [v]; linarith [Z.rp]).trans (R.lower a b)) (box R u v.le)

variable [FiniteDimensional ℂ E]

theorem open_reaches (m : Z.reaches R b (x,z)) :
    ∀ᶠ y in 𝓝 (x,z), Z.reaches R b y :=
  stable m (R.proj_cont b).continuousAt continuousAt_id

theorem side_at (m : Z.reaches R b (R.mark x a c)) (h : x ∈ ball p Z.δ)
    (u : |a| ≤ 2*Z.r) (v : |b| = 2*Z.r) :
    D.Aligned Z.q (Z.side R b) (R.mark x a c) := by
  refine ⟨m (right_mem_segment ..),extend_at m (R.proj_cont b).continuousAt ?_⟩
  rw [R.proj_mark]
  exact (rim_endpoint h R u v).1.mono fun _ k => k.2

theorem side_limit (m : Z.reaches R b (R.mark x a c)) (h : x ∈ ball p Z.δ)
    (u : |a| ≤ 2*Z.r) (v : |b| = 2*Z.r) (l : |c| ≤ 2*Z.r) :
    Limited A Z.q (Z.side R b) (R.mark x a c) (Z.C*(5*Z.r)+Z.M*(4*Z.r)) := by
  intro w k
  unfold side extend
  rw [R.proj_mark]
  rw [reaches,R.proj_mark] at m
  refine (carry_bound m k (rim_endpoint h R u v).2 (M := Z.M) ?_).trans ?_
  · rw [R.seg]
    rintro _ ⟨d,y,rfl⟩
    exact (Z.inside x h _ (box R u (column_abs y v.le l))).2
  rw [R.dist]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (by linarith)) Z.mp.le)

end Cylinder
end Data
end FormFamily

end Tilt
end SphereIntegrality
end
