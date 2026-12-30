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

public import LeanK6.LinkInvariants.HeightIntervals.Deform

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4200

namespace LeanK6.Divisibility.Slabs
open LinkPosition Set Filter Topology
open scoped Classical
variable {V : Type*} {σ : Equiv.Perm V} {x y z X Y Z : V → ℝ}
    {i j k v : V} {a b c t u h : ℝ}

def SingleTie (y : V → ℝ) (i j : V) : Prop :=
  i ≠ j ∧ y i = y j ∧ ∀ k l, k ≠ l → y k = y l → EdgeEq i j k l

theorem adjacent_slopes (r : Regular x y) (u : i ≠ j) (v : i ≠ k)
    (eq : slope x y i j = slope x y i k) : j = k := by
  by_contra n
  apply r.triple _ _ _ u v n
  rw [xAt,eq]
  exact xAt_second x y _ _ (r.inj.ne v)

theorem regular_directions {l : V} (r : Regular x y) (u : i ≠ j) (v : k ≠ l)
    (eq : slope x y i j = slope x y k l) : EdgeEq i j k l := by
  by_cases a : i = k
  · subst k
    exact .inl ⟨rfl,adjacent_slopes r u v eq⟩
  by_cases b : i = l
  · subst l
    exact .inr ⟨rfl,adjacent_slopes r u v.symm (eq.trans (slope_symm _ _ _ _))⟩
  by_cases c : j = k
  · subst k
    exact .inr ⟨adjacent_slopes r u.symm v ((slope_symm _ _ _ _).trans eq),rfl⟩
  by_cases d : j = l
  · subst l
    exact .inl ⟨adjacent_slopes r u.symm v.symm
      ((slope_symm _ _ _ _).trans (eq.trans (slope_symm _ _ _ _))),rfl⟩
  exact (r.parallel ⟨i,j,k,l,u,a,b,c,d,v⟩ eq).elim

theorem linear_tie (r : Regular x y) (z : V → ℝ)
    (ab : a + b = 1) (e : ∀ i, z i = a * y i + b * x i) (ne : i ≠ j) (m : z i = z j) : SingleTie z i j := by
  have b0 : b ≠ 0 := by
    intro hb
    rw [e,e,hb,zero_mul,zero_mul,add_zero,add_zero] at m
    rw [hb,add_zero] at ab
    rw [ab,one_mul,one_mul] at m
    exact r.inj.ne ne m
  have u {i j : V} (ne : i ≠ j) (w : z i = z j) : slope x y i j = -a/b := by
    rw [e,e] at w
    unfold LinkPosition.slope
    rw [div_eq_div_iff (sub_ne_zero.mpr (r.inj.ne ne).symm) b0]
    linarith
  exact ⟨ne,m,fun _ _ n h => regular_directions r ne n ((u ne m).trans (u n h).symm)⟩

theorem dense_regular_y [Finite V] (h : Function.Injective y) :
    Dense {x : V → ℝ | Regular x y} := by
  let := Fintype.ofFinite V
  apply Metric.dense_iff.mpr
  intro x δ hδ
  obtain ⟨u,hu,r⟩ := exists_regular_fixed_y x h hδ
  exact ⟨u,Metric.mem_ball.mpr ((dist_pi_lt_iff hδ).mpr (fun i => hu i)),r⟩

theorem open_regular_y [Finite V] (y : V → ℝ) : IsOpen {x : V → ℝ | Regular x y} := by
  exact isOpen_iff_mem_nhds.mpr fun _ r => eventually_regular tendsto_id tendsto_const_nhds r

end LeanK6.Divisibility.Slabs
end

