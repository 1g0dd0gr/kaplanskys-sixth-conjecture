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

public import LeanK6.LinkInvariants.RadialProjection.Complete

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Radial
open SpatialBraid LinkLimit LinkApprox Framing LeanK6.Statements.Links
open LeanK6.ColoredSpheres.Braid LeanK6.PeriodMaps.Sphere.Geo
open Set Filter Topology Function Annulus Annulus.Leg
open scoped Classical ContDiff Real
variable {m n : ℕ} {g : Equiv.Perm (Fin m)} {b : Travel g} {i j : Fin m}
    {s t u r a d ε y z : ℝ} {I J C : Type*} {l : Filter I} {k : Filter J}
    {D : Type} {es : List (SpatialBraid.Event m)} {e f : SpatialBraid.Event m} {A B : Leg m}
    {P Q : Leg m → ℝ → E3} {F : I → Leg m → ℝ → E3}

structure Nested (P : Leg m → ℝ → E3) : Prop where
  lower : StrictAnti (fun i => low P i 1)
  upper : StrictMono (fun i => high P i 1)
  below : ∀ i, low P i 1 < 0
  above : ∀ i, 0 < high P i 1

theorem low_limit (w : Follows l F (arc b ε)) (i : Fin m) :
    Tendsto (fun j => low (F j) i 1) l (𝓝 (-reach ε i)) := by
  have h := coord_limit (w.fixed (fall i) (-(1/4))) 1
  rw [arc_bot] at h
  exact h

theorem high_limit (w : Follows l F (arc b ε)) (i : Fin m) :
    Tendsto (fun j => high (F j) i 1) l (𝓝 (reach ε i)) := by
  have h := coord_limit (w.fixed (fall i) (1/4)) 1
  rw [arc_top] at h
  exact h

theorem nested (h : Thin b ε es) (w : Follows l F (arc b ε)) :
    ∀ᶠ i in l, Nested (F i) := by
  have g : ∀ᶠ p in l, ∀ i j, i < j →
      low (F p) j 1 < low (F p) i 1 ∧ high (F p) i 1 < high (F p) j 1 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases q : i < j
    · have u := reach_mono h.pos q
      exact (((low_limit w j).eventually_lt (low_limit w i) (neg_lt_neg u)).and
        ((high_limit w i).eventually_lt (high_limit w j) u)).mono fun _ g _ => g
    exact Eventually.of_forall fun _ e => (q e).elim
  have z : ∀ᶠ p in l, ∀ i, low (F p) i 1 < 0 ∧ 0 < high (F p) i 1 := by
    refine eventually_all.mpr fun i => ?_
    have e : 0 < reach ε i := Real.exp_pos _
    exact ((low_limit w i).eventually (gt_mem_nhds (neg_lt_zero.mpr e))).and
      ((high_limit w i).eventually (lt_mem_nhds e))
  filter_upwards [g,z] with p G Z
  exact ⟨fun _ _ u => (G _ _ u).1,fun _ _ u => (G _ _ u).2,fun _ => (Z _).1,fun _ => (Z _).2⟩

theorem Nested.lo (h : Nested P) (j : Joined g P) (i : Fin m) (A : Leg m) :
    Zone P A (low P i 1) ↔ i < botIndex A := by
  unfold Zone
  rw [j.bot,j.top,mem_Ioo,and_iff_left ((h.below i).trans (h.above _))]
  exact h.lower.lt_iff_gt

theorem Nested.hi (h : Nested P) (j : Joined g P) (i : Fin m) (A : Leg m) :
    Zone P A (high P i 1) ↔ i < topIndex g A := by
  unfold Zone
  rw [j.bot,j.top,mem_Ioo,and_iff_right ((h.below _).trans (h.above i))]
  exact h.upper.lt_iff_lt

theorem birth_order (h : Thin b ε es) (r : Tracks l F (arc b ε))
    (f : ∀ᶠ i in l, Joined g (F i)) :
    ∀ᶠ j in l, ∀ i, ∀ᶠ s in 𝓝[>] (-(1/4) : ℝ),
      F j (fall i) s 0 < low (F j) i 0 ∧ low (F j) i 0 < F j (rise i) s 0 := by
  refine eventually_all.mpr fun i => ?_
  have v := tip_bot h.smooth ε i
  obtain ⟨a,b,d,q⟩ := r (rise i) _ _ v.1
  obtain ⟨x,y,z,w⟩ := r (fall i) (-(1/4)) (-skew 0) (by simpa using v.2)
  filter_upwards [f,q,w] with j hj qj wj
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds d),
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds z)] with s hs st sx
  have u := qj d st hs
  have v := wj z sx hs
  simp only [comp_apply,neg_skew,skew_apply,zero_mul,add_zero,hj.lower,low] at u v
  exact ⟨neg_lt_neg_iff.mp v,u⟩

end LeanK6.Divisibility.Radial
end

