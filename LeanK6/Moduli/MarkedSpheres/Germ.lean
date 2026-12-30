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

public import LeanK6.Moduli.MarkedSpheres.Basis

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Chart
variable {C : Tree m} [NeZero r] {x : Stable m r} (c : Chart C x) (hm : 2 ≤ m)

theorem enter_forget (p : c.space) : forget (c.enter hm p) = p.val.1 :=
  congrArg (fun u : c.space => u.val.1) ((c.homeomorph hm).apply_symm_apply p)

theorem enter_parameters (p : c.space) : C.parameters (c.enter hm p) = p.val.2 :=
  congrArg (fun u : c.space => u.val.2) ((c.homeomorph hm).apply_symm_apply p)

theorem enter_vicinity (p : c.space) : c.enter hm p ∈ C.vicinity := c.small (c.sub (c.enter_mem hm p))

theorem center_fiber {p : c.space} (h : p.val.1 = forget x) : c.enter hm p = x := by
  have eq := (c.enter_forget hm p).trans h
  have e : project (c.enter hm p) = C.coord := (same_curve.mp eq).trans c.represents
  have l : p = c.read ⟨x,c.center⟩ := by
    refine Subtype.ext (Prod.ext h (funext fun V => ?_))
    exact ((congrFun (c.enter_parameters hm p).symm V).trans
      ((Tree.axis V).section_zero e)).trans ((Tree.axis V).section_zero c.represents).symm
  rw [l,c.entered]

end Chart

namespace RootCurve.Family.Basis
variable {Y : Type*} [TopologicalSpace Y] {C : Tree m} [NeZero r] {x : Stable m r}
variable {F : Family m r Y} {hm : 2 ≤ m} {z : Y} {v : Index m → ℂ}
variable (b : F.Basis hm C z v) (c : Chart C x) (w : (F.atPoint z).base ∈ c.base)

def point : c.space :=
  ⟨((F.atPoint z).base,fun V => v (.inr (Tree.cut V)) * (F.atPoint z).sectionVal (.inr (Tree.cut V))),
    w,fun V => by
      have e := F.normalize hm b.mem (b.roots (.inr (Tree.cut V)))
      change _ = (Tree.cut V).parameter C _ at e
      rw [Cut.parameter,dite_eq_left (show (Tree.cut V).val ∈ C.vertices from V.val.property)] at e
      exact e⟩

theorem recover (k : Index m) :
    v k * (F.atPoint z).sectionVal k = localRoot C (c.enter hm (b.point c w)) k := by
  rcases k with i|S
  · exact (pow_eq_zero_iff (NeZero.ne r)).mp (F.normalize hm b.mem (b.roots (.inl i)))
  change _ = S.sectionRoot C _
  by_cases h : S.val ∈ C.vertices
  · rw [Cut.sectionRoot,dite_eq_left h]
    exact congrFun (c.enter_parameters hm (b.point c w)).symm (S.strand h)
  rw [b.off S h,Cut.sectionRoot,dite_eq_right h]

def arrow : Arrow hm (standard (c.enter_vicinity hm (b.point c w))) (F.atPoint z) where
  eq := (c.enter_forget hm (b.point c w)).symm
  scale := v
  ne := b.nonzero
  linear k := by
    change 1 * v k ^ r = changeAt hm (F.atPoint z).tree C (forget (c.enter hm (b.point c w))) k * _
    rw [one_mul,b.roots,F.fixed,c.enter_forget]
    rfl
  sections := b.recover c w

end RootCurve.Family.Basis

end LeanK6.Divisibility.Moduli
end
