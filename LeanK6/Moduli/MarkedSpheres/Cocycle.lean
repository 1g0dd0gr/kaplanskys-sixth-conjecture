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

public import LeanK6.Moduli.MarkedSpheres.DivisorChange

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Cut
variable (S : Cut m) {C D E : Tree m} [NeZero r] {x : Stable m r}

theorem change_one (C : Tree m) (x : Stable m r) :
    S.transitionRoot C C x = 1 := by
  by_cases a : S.val ∈ C.vertices
  · rw [transitionRoot,dite_eq_left a,dite_eq_left a,Tree.Axis.change_one]
  simp [transitionRoot,a,sectionRoot]

theorem cocycle (h : x ∈ C.vicinity) (k : x ∈ D.vicinity) (l : x ∈ E.vicinity) :
    S.transitionRoot C D x * S.transitionRoot D E x = S.transitionRoot C E x := by
  by_cases a : S.val ∈ (reconstruct x).vertices
  · obtain ⟨b,d⟩ := S.active h k a
    have f := (S.active k l a).2
    simp only [transitionRoot,dite_eq_left b,dite_eq_left d,dite_eq_left f]
    exact Tree.Axis.cocycle (Tree.axis (strand S b)) (Tree.axis (strand S d))
      (Tree.axis (strand S f)) rfl (Tree.mem_locus.mpr h) (Tree.mem_locus.mpr k) rfl
      (Tree.mem_locus.mpr l)
  apply mul_right_cancel₀ ((S.zero h).not.mpr a)
  rw [mul_comm (S.transitionRoot C D x),mul_assoc,S.transport h k,S.transport k l,S.transport h l]

theorem compatible (h : x ∈ C.vicinity) (k : x ∈ D.vicinity) (z : Gauge m r) :
    S.transitionRoot C D (rotate z x) * (S.factor C z).val.val =
      (S.factor D z).val.val * S.transitionRoot C D x := by
  by_cases a : S.val ∈ (reconstruct x).vertices
  · obtain ⟨b,d⟩ := S.active h k a
    simp only [transitionRoot,factor,dite_eq_left b,dite_eq_left d]
    exact Tree.Axis.compatible (Tree.axis (strand S b)) (Tree.axis (strand S d))
      rfl (Tree.mem_locus.mpr h) (Tree.mem_locus.mpr k) z
  have u {T : Tree m} (e : x ∈ T.vicinity) : rotate z x ∈ T.vicinity := by
    rw [← Tree.mem_locus,same_curve.mpr (project_rotate z x),Tree.mem_locus]
    exact e
  apply mul_right_cancel₀ ((S.zero h).not.mpr a)
  rw [mul_assoc,mul_assoc,← S.rotate_root h,S.transport (u h) (u k),S.transport h k,
    S.rotate_root k]

end Cut

end LeanK6.Divisibility.Moduli
end
