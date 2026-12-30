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

public import LeanK6.Moduli.MarkedSpheres.RootCurve

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace RootCurve
variable [NeZero r] (hm : 2 ≤ m) {C D E : Tree m} {x y u : Stable m r}

theorem around (x : Stable m r) : x ∈ (reconstruct x).vicinity :=
  Tree.vicinity_self (reconstruct_coord x).symm

def standard (h : x ∈ C.vicinity) : RootCurve m r where
  tree := C
  base := forget x
  mem := Tree.mem_locus.mpr h
  coeff := 1
  sectionVal := localRoot C x
  power k := (one_mul _).trans (local_power h k)

def fromStable (x : Stable m r) := standard (around x)

theorem project_eq {g : Gauge m r} (e : rotate g y = x) : forget y = forget x :=
  orbit_iff.mp ⟨g,e⟩

theorem belongs (h : y ∈ D.vicinity) {g : Gauge m r} (e : rotate g y = x) : x ∈ D.vicinity :=
  Tree.mem_locus.mp ((project_eq e) ▸ Tree.mem_locus.mpr h)

def lift (h : x ∈ C.vicinity) (k : y ∈ D.vicinity) (g : Gauge m r) (e : rotate g y = x) :
    Arrow hm (standard h) (standard k) where
  eq := project_eq e
  scale i := rescale hm D C x i * (weightAt hm D g i).val.val
  ne i := mul_ne_zero (rescale_ne hm (belongs k e) h i) (weightAt hm D g i).val.ne_zero
  linear i := by
    change 1 * (_ * _) ^ r = changeAt hm D C (forget x) i * 1
    rw [one_mul,mul_pow,rescale_power hm (belongs k e) h,(mem_rootsOfUnity' r _).mp
      (weightAt hm D g i).property]
  sections i := by
    change _ * localRoot D y i = localRoot C x i
    rw [mul_assoc,← local_rotate hm k,e,rescale_section hm (belongs k e) h]

theorem lift_id (h : x ∈ C.vicinity) : lift hm h h 1 (rotate_one _) = Arrow.identity hm _ := by
  refine Arrow.ext fun i => ?_
  rw [lift,Arrow.identity]
  simp only [weight_one,rescale_self,one_mul]
  rfl

theorem lift_comp (h : x ∈ C.vicinity) (k : y ∈ D.vicinity) (l : u ∈ E.vicinity)
    {g t : Gauge m r} (a : rotate g y = x) (b : rotate t u = y)
    (e : rotate (g*t) u = x) :
    Arrow.join (lift hm h k g a) (lift hm k l t b) = lift hm h l (g*t) e := by
  refine Arrow.ext fun i => ?_
  have v := rescale_acts hm (belongs l b) k i g
  rw [a] at v
  simp only [Arrow.join,lift,weight_mul]
  rw [mul_assoc,← mul_assoc (weightAt hm D g i).val.val,← v]
  change _ = rescale hm E C x i * ((weightAt hm E g i).val.val * (weightAt hm E t i).val.val)
  rw [← rescale_trans hm (belongs l e) (belongs k a) h]
  ac_rfl

end RootCurve

end LeanK6.Divisibility.Moduli
end
