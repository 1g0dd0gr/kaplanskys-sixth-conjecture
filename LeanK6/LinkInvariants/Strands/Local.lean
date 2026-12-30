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

public import LeanK6.LinkInvariants.Strands.Cycles

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.Strands
open Geometry LinkApprox LinkLimit SphericalLinks
open Set Filter Topology Function
open scoped Classical
variable {m n : ℕ} {s t u r a b d ε : ℝ} {I J V W C D B : Type} {σ : Equiv.Perm V}
    {i j : V} {S : Stereo} {p q z w : E3}

def elbow (p q w : E3) (s : ℝ) : E3 :=
  q + min s 0 • (q-p) + max s 0 • (w-q)

theorem elbow_pos (p q w : E3) (h : 0 ≤ s) : elbow p q w s = blend q w s := by
  rw [elbow,min_eq_right h,max_eq_left h,zero_smul,add_zero,blend_eq]

theorem elbow_neg (p q w : E3) (h : s ≤ 0) : elbow p q w s = blend p q (s+1) := by
  rw [elbow,min_eq_left h,max_eq_right h,zero_smul,add_zero,blend_eq]
  module

theorem elbow_increasing {P : Probe} (u : P p < P q) (v : P q < P w) :
    StrictMono (P ∘ elbow p q w) := by
  intro s t h
  simp only [comp_apply]
  rcases le_total 0 s with b|b
  · rw [elbow_pos _ _ _ b,elbow_pos _ _ _ (b.trans h.le)]
    exact test_along v h
  rcases le_total t 0 with a|a
  · rw [elbow_neg _ _ _ b,elbow_neg _ _ _ a]
    exact test_along u (by linarith)
  rw [elbow_neg _ _ _ b,elbow_pos _ _ _ a]
  by_cases k : s = 0
  · rw [k,zero_add,blend_one]
    simpa only [blend_zero] using test_along v (k ▸ h : 0 < t)
  have g := test_along u (show s+1 < 1 by linarith [b.lt_of_ne k])
  rw [blend_one] at g
  rcases a.eq_or_lt with e|e
  · rwa [← e,blend_zero]
  exact g.trans (by simpa only [blend_zero] using test_along v e)

theorem follow_near (σ : Equiv.Perm V) (x : V → E3) (i : V)
    (b : s ∈ Ioo (-1:ℝ) 1) :
    follow σ x i s = elbow (x (σ.symm i)) (x i) (x (σ i)) s := by
  rcases le_total 0 s with k|k
  · rw [elbow_pos _ _ _ k,follow_unit _ _ _ ⟨k,b.2.le⟩]
  have a := follow_add σ x i (s+1) (-1)
  rw [Int.cast_neg,Int.cast_one,add_neg_cancel_right,zpow_neg_one,
    follow_unit _ _ _ (show s+1 ∈ Icc (0:ℝ) 1 from ⟨by linarith [b.1],by linarith⟩)] at a
  rw [elbow_neg _ _ _ k,a]
  simp

theorem follow_formula (σ : Equiv.Perm V) (x : V → E3) (i : V) (k : ℤ)
    (u : s - k ∈ Ioo (-1:ℝ) 1) :
    follow σ x i s = elbow (x (σ.symm ((σ^k) i))) (x ((σ^k) i)) (x (σ ((σ^k) i))) (s-k) := by
  rw [← follow_near _ _ _ u,← follow_add,sub_add_cancel]

theorem step_mem (s : ℝ) : s - ⌊s⌋ ∈ Ioo (-1:ℝ) 1 :=
  ⟨(show (-1:ℝ) < 0 by norm_num).trans_le (Int.fract_nonneg s),Int.fract_lt_one s⟩

variable [TopologicalSpace I] {X : I → V → E3}

theorem continuous_track (u : ∀ i, Continuous fun y => X y i) (σ : Equiv.Perm V) (c : Loop σ) :
    Continuous (fun y : I × ℝ => track σ (X y.1) c y.2) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let k := ⌊steps c * y.2⌋
  let j := (σ^k) c.out
  let a (z : I × ℝ) := steps c*z.2 - (k:ℝ)
  have p : Continuous a := by unfold a;fun_prop
  have h : Continuous (fun z : I × ℝ => elbow (X z.1 (σ.symm j)) (X z.1 j)
      (X z.1 (σ j)) (a z)) := by
    have b (i : V) : Continuous (fun z : I × ℝ => X z.1 i) := (u i).comp continuous_fst
    unfold elbow
    exact ((b j).add ((p.min continuous_const).smul ((b j).sub (b _)))).add
      ((p.max continuous_const).smul ((b _).sub (b j)))
  refine (h.continuousAt (x:=y)).congr_of_eventuallyEq ?_
  filter_upwards [(p.tendsto y).eventually (isOpen_Ioo.eventually_mem (step_mem _))] with z h
  exact follow_formula _ _ _ k h

end LeanK6.Divisibility.Strands
end

