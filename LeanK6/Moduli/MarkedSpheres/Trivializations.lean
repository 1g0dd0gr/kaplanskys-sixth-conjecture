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

public import LeanK6.Moduli.MarkedSpheres.Lines

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable [NeZero r] (hm : 2 ≤ m) {C D E : Tree m} {x : Stable m r}

theorem rescale_self (C : Tree m) (x : Stable m r) (k : Index m) : rescale hm C C x k = 1 := by
  rcases k with i|S
  · exact Distance.tangent_unit _ _ _
  exact S.change_one _ _

variable (a : x ∈ C.vicinity) (b : x ∈ D.vicinity)
include a b

theorem rescale_trans (d : x ∈ E.vicinity) (k : Index m) :
    rescale hm C D x k * rescale hm D E x k = rescale hm C E x k := by
  rcases k with i|S
  · exact Distance.tangent_cocycle (Distance.marking_at hm (Tree.mem_locus.mpr a) i)
      (Distance.marking_at hm (Tree.mem_locus.mpr b) i)
      (Distance.marking_at hm (Tree.mem_locus.mpr d) i)
  exact S.cocycle a b d

theorem rescale_acts (k : Index m) (z : Gauge m r) :
    rescale hm C D (rotate z x) k * (weightAt hm C z k).val.val =
      (weightAt hm D z k).val.val * rescale hm C D x k := by
  rcases k with i|S
  · exact Distance.tangent_equivariant (Distance.marking_at hm (Tree.mem_locus.mpr a) i)
      (Distance.marking_at hm (Tree.mem_locus.mpr b) i) z
  exact S.compatible a b z

theorem rescale_section (k : Index m) :
    rescale hm C D x k * localRoot C x k = localRoot D x k := by
  rcases k with i|S
  · exact mul_zero _
  exact S.transport a b

theorem rescale_power (k : Index m) :
    rescale hm C D x k ^ r = changeAt hm C D (forget x) k := by
  rcases k with i|S
  · exact Distance.tangent_power (Distance.marking_at hm (Tree.mem_locus.mpr a) i)
      (Distance.marking_at hm (Tree.mem_locus.mpr b) i)
  exact S.transition_power a b

theorem rescale_ne (k : Index m) : rescale hm C D x k ≠ 0 :=
  left_ne_zero_of_mul_eq_one ((rescale_trans hm a b a k).trans (rescale_self hm C x k))

theorem rescale_continuous (k : Index m) :
    ContinuousAt (fun y => rescale hm C D y k) x := by
  rcases k with i|S
  · exact Distance.tangent_continuous (Distance.marking_at hm (Tree.mem_locus.mpr a) i)
      (Distance.marking_at hm (Tree.mem_locus.mpr b) i)
  exact S.transition_continuous a b

theorem weight_agree (z : Gauge m r) (h : rotate z x = x) (k : Index m) :
    weightAt hm C z k = weightAt hm D z k := by
  have t := rescale_acts hm a b k z
  rw [h,mul_comm] at t
  exact Subtype.ext (Units.ext (mul_right_cancel₀ (rescale_ne hm a b k) t))

end LeanK6.Divisibility.Moduli
end
