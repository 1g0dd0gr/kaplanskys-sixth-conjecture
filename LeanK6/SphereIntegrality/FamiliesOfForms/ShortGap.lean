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
public import LeanK6.SphereIntegrality.FamiliesOfForms.MatchLine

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

theorem axis_level (Z : D.Cylinder p) (R : Axes) (l : 0 < |d|) (k : |d| ≤ 2*Z.r) :
    ∀ᶠ y in 𝓝 (R.mark p 0 d),
      D.Aligned Z.q Z.H y ∧ Limited A Z.q Z.H y (Z.C*|d|) := by
  have w : ‖R.atXY 0 d‖ = |d| := le_antisymm
    (by simpa only [abs_zero,zero_add] using R.upper 0 d) (R.lower 0 d)
  have u := Z.axis (R.atXY 0 d) (norm_pos_iff.mp (w.symm ▸ l))
    (by rw [w]; linarith [Z.rp])
  rw [w] at u
  exact u

theorem axis_piece (Z : D.Cylinder p) (R : Axes)
    (v : |b| = 2*Z.r) (l : 0 < |c|) (k : |c| ≤ 2*Z.r) (t : c*b ≥ 0) :
    ∀ᶠ y in 𝓝 (p,(0:ℝ)),
      (∀ w ∈ segment ℝ (R.mark y.1 y.2 b) (R.mark y.1 y.2 c), D.Aligned Z.q Z.H w) ∧
      Limited A Z.q Z.H (R.mark y.1 y.2 c) (Z.C*|c|) := by
  have h : ∀ᶠ y in 𝓝 (p,(0:ℝ)), ∀ d ∈ uIcc b c, D.Aligned Z.q Z.H (R.mark y.1 y.2 d) := by
    apply isCompact_uIcc.eventually_forall_of_forall_eventually
      (P := fun y : E × ℝ => fun d => D.Aligned Z.q Z.H (R.mark y.1 y.2 d))
    intro d m
    have j : Continuous (fun y : (E × ℝ) × ℝ => R.mark y.1.1 y.1.2 y.2) := by
      unfold Axes.mark Axes.atXY
      fun_prop
    exact j.continuousAt.eventually
      ((Z.axis_level R (l.trans_le (Z.endpoints k v t m)) (column_abs m v.le k)).mono
        fun _ a => a.1)
  have u : Continuous (fun y : E × ℝ => R.mark y.1 y.2 c) := by
    unfold Axes.mark Axes.atXY
    fun_prop
  filter_upwards [h,u.continuousAt.eventually (Z.axis_level R l k)] with y a r
  rw [R.seg]
  exact ⟨by rintro _ ⟨d,m,rfl⟩; exact a d m,r.2⟩

variable [FiniteDimensional ℂ E]

theorem cut_bound (h : x ∈ ball p Z.δ) (u : |a| ≤ 2*Z.r)
    (v : |b| = 2*Z.r) (k : |c| ≤ 2*Z.r) (l : c ∈ uIcc b 0)
    (i : ∀ w ∈ segment ℝ (R.mark x a b) (R.mark x a c), D.Aligned Z.q Z.H w)
    (j : Limited A Z.q Z.H (R.mark x a c) (Z.C*|c|)) (m : Z.crosses R x a) :
    Limited A Z.q (Z.side R b) (R.mark x a 0) ((Z.C+Z.M)*|c|) := by
  have n : |(0:ℝ)| ≤ 2*Z.r := by rw [abs_zero]; exact Z.pos.le
  have w := top_bottom m v n
  rw [reaches,R.proj_mark] at w
  have r := R.along (x := x) (a := a) l
  have o : segment ℝ (R.mark x a c) (R.mark x a 0) ⊆ D.locus Z.q :=
    ((convex_segment ..).segment_subset r (right_mem_segment ..)).trans w
  intro f d
  have e := carry_join (H := Z.H) (J := Z.H) w r
    (fun _ q => (carry_eq (D := D) (q := Z.q) (fun y u => (i y u).1)
      (fun y u => (i y u).2) q).symm) d
  rw [side,extend,R.proj_mark,e]
  have b : ∀ y ∈ segment ℝ (R.mark x a c) (R.mark x a 0), Tight A Z.q Z.M y := by
    rw [R.seg]
    rintro _ ⟨t,m,rfl⟩
    exact (Z.inside _ h _ (box R u (column_abs m k n))).2
  simpa only [R.dist,zero_sub,abs_neg,add_mul] using carry_bound o d j b

theorem side_small (Z : D.Cylinder p) (R : Axes) (v : |b| = 2*Z.r) (e : 0 < ε) :
    ∀ᶠ y in 𝓝 (p,(0:ℝ)), Z.crosses R y.1 y.2 →
      Limited A Z.q (Z.side R b) (R.mark y.1 y.2 0) ε := by
  have P := Z.pos
  have B : 0 < Z.C + Z.M := add_pos Z.cp Z.mp
  let L := min (2*Z.r) (ε/(Z.C+Z.M))
  have l : 0 < L := lt_min P (div_pos e B)
  have k : L ≤ 2*Z.r := min_le_left _ _
  have j : ∃ c, |c| = L ∧ c*b ≥ 0 ∧ c ∈ uIcc b 0 := by
    rcases (abs_eq P.le).mp v with rfl|rfl
    · exact ⟨L,abs_of_pos l,mul_nonneg l.le P.le,mem_uIcc_of_ge l.le k⟩
    exact ⟨-L,(abs_neg _).trans (abs_of_pos l),mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr l.le) (neg_nonpos.mpr P.le),mem_uIcc_of_le (neg_le_neg k) (neg_nonpos.mpr l.le)⟩
  obtain ⟨c,d,t,w⟩ := j
  have k' : |c| ≤ 2*Z.r := d.trans_le k
  have h : ∀ᶠ y in 𝓝 (p,(0:ℝ)), y.1 ∈ ball p Z.δ ∧ |y.2| < 2*Z.r :=
    (continuous_fst.continuousAt.eventually (isOpen_ball.eventually_mem (mem_ball_self Z.dp))).and
      (continuous_snd.abs.continuousAt.eventually (gt_mem_nhds (by simpa using P)))
  filter_upwards [h,Z.axis_piece R v (l.trans_eq d.symm) k' t] with y m n a f g
  exact (cut_bound m.1 m.2.le v k' w n.1 n.2 a f g).trans (by
    rw [d,mul_comm]
    exact (le_div_iff₀ B).mp (min_le_right _ _))

theorem agree_small (Z : D.Cylinder p) (R : Axes) (e : 0 < ε) :
    ∀ᶠ y in 𝓝 (p,(0:ℝ)), Z.crosses R y.1 y.2 → Z.agrees R y.1 y.2 (fun w => ‖w‖ ≤ ε) := by
  filter_upwards [Z.side_small R Z.height (half_pos e),Z.side_small R Z.neg_height (half_pos e)]
    with y l m r w k
  exact (norm_sub_le _ _).trans ((add_le_add (l r w k) (m r w k)).trans_eq (add_halves _))

end Cylinder
end Data
end FormFamily

end Tilt
end SphereIntegrality
end
