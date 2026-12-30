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

public import LeanK6.Moduli.MarkedSpheres.Divisors

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Cut

variable (S : Cut m) {C D E : Tree m} [NeZero r] {x : Stable m r}
variable (h : x ∈ C.vicinity) (k : x ∈ D.vicinity)

theorem trivial_change (n : ¬ (S.val ∈ C.vertices ∧ S.val ∈ D.vertices)) :
    S.transitionRoot C D (r:=r) = fun y => S.sectionRoot D y / S.sectionRoot C y := by
  funext y
  unfold transitionRoot
  split
  · rename_i a
    rw [dite_eq_right (show S.val ∉ D.vertices from fun b => n ⟨a,b⟩)]
  rfl

include h k

theorem active (z : S.val ∈ (reconstruct x).vertices) : S.val ∈ C.vertices ∧ S.val ∈ D.vertices :=
  ⟨(h : C.Contraction (reconstruct x)) z,(k : D.Contraction (reconstruct x)) z⟩

theorem transition_power :
    S.transitionRoot C D x ^ r = S.transition C D (forget x) := by
  by_cases a : S.val ∈ C.vertices
  · by_cases b : S.val ∈ D.vertices
    · rw [transitionRoot,transition,dite_eq_left a,dite_eq_left a,dite_eq_left b,dite_eq_left b]
      exact Tree.Axis.change_power (Tree.axis (strand S a)) (Tree.axis (strand S b)) rfl (Tree.mem_locus.mpr h) (Tree.mem_locus.mpr k)
    rw [transitionRoot,transition,dite_eq_left a,dite_eq_left a,dite_eq_right b,dite_eq_right b,
      div_pow,S.section_power h,S.section_power k]
  rw [transitionRoot,transition,dite_eq_right a,dite_eq_right a,div_pow,
    S.section_power h,S.section_power k]

theorem transport : S.transitionRoot C D x * S.sectionRoot C x = S.sectionRoot D x := by
  by_cases a : S.val ∈ C.vertices ∧ S.val ∈ D.vertices
  · rw [transitionRoot,sectionRoot,sectionRoot,dite_eq_left a.1,dite_eq_left a.1,
      dite_eq_left a.2,dite_eq_left a.2]
    exact (Tree.Axis.change_parameter (Tree.axis (strand S a.1)) (Tree.axis (strand S a.2)) rfl (Tree.mem_locus.mpr h) (Tree.mem_locus.mpr k)).symm
  rw [S.trivial_change a,div_mul_cancel₀ _ ((S.zero h).not.mpr (mt (S.active h k) a))]

theorem transition_ne : S.transitionRoot C D x ≠ 0 := by
  by_cases a : S.val ∈ C.vertices ∧ S.val ∈ D.vertices
  · rw [transitionRoot,dite_eq_left a.1,dite_eq_left a.2]
    exact Tree.Axis.change_ne (Tree.axis (strand S a.1)) (Tree.axis (strand S a.2)) rfl (Tree.mem_locus.mpr h) (Tree.mem_locus.mpr k)
  have ne := mt (S.active h k) a
  rw [S.trivial_change a]
  exact div_ne_zero ((S.zero k).not.mpr ne) ((S.zero h).not.mpr ne)

theorem transition_continuous : ContinuousAt (S.transitionRoot C D) x := by
  by_cases a : S.val ∈ C.vertices ∧ S.val ∈ D.vertices
  · unfold transitionRoot
    simp only [dite_eq_left a.1,dite_eq_left a.2]
    exact Tree.Axis.change_continuous (Tree.axis (strand S a.1)) (Tree.axis (strand S a.2)) rfl (Tree.mem_locus.mpr h) (Tree.mem_locus.mpr k)
  rw [S.trivial_change a]
  exact (S.section_continuous k).div (S.section_continuous h) ((S.zero h).not.mpr (mt (S.active h k) a))

end Cut

end LeanK6.Divisibility.Moduli
end
