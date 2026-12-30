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

public import LeanK6.Rigidity.Pentagon.Grafting

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.RootForms.Refinement.Graft

open CategoryTheory Topology Filter
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open scoped unitInterval Classical

variable {m r : ℕ} [NeZero r]

namespace Branch
variable {x y z : Branch r} {a : ℕ}

def binary (x y : Branch r) : Branch r :=
  ((fork r).joinAt 0 x).joinAt x.count y

def finalPair (x y : Branch r) : Branch r :=
  y.joinAt 0 ((fork r).joinAt 1 x)

theorem count_binary (hx : 1 ≤ x.count) (hy : 1 ≤ y.count) :
    (binary x y).count = x.count + y.count := by
  have f : (fork r).count = 2 := rfl
  have h := count_join (x:=fork r) (a:=0) (by omega) hx
  rw [binary,count_join (by omega) hy,h]
  omega

theorem count_final (hx : 1 ≤ x.count) (hy : 1 ≤ y.count) :
    (finalPair x y).count = x.count + y.count := by
  have f : (fork r).count = 2 := rfl
  have h := count_join (x:=fork r) (a:=1) (by omega) hx
  rw [finalPair,count_join hy (by omega),h]
  omega

theorem Ordered.binary (hx : x.Ordered) (hy : y.Ordered) :
    (Branch.binary x y).Ordered := (ordered_fork.join hx _).join hy _

theorem Ordered.finalPair (hx : x.Ordered) (hy : y.Ordered) :
    (Branch.finalPair x y).Ordered := hy.join (ordered_fork.join hx _) _

theorem binary_join (ha : a < x.count) (hy : 1 ≤ y.count) (hz : 1 ≤ z.count) :
    x.joinAt a (binary y z) = ((x.joinAt a (fork r)).joinAt a y).joinAt (a+y.count) z := by
  have f : (fork r).count = 2 := rfl
  have h := count_join (x:=fork r) (a:=0) (by omega) hy
  rw [binary,nested ha (by omega) hz,nested ha (by omega) hy,Nat.add_zero]

theorem final_join (hx : 1 ≤ x.count) (hy : 1 ≤ y.count) (hz : 1 ≤ z.count) :
    (finalPair y z).joinAt 0 x = z.joinAt 0 (((fork r).joinAt 0 x).joinAt x.count y) := by
  have f : (fork r).count = 2 := rfl
  have u := disjoint (x:=fork r) (a:=0) (b:=1) (c:=x.count) (by decide) (by omega)
    hy hx (by omega)
  rw [← u,nested hz _ hx]
  · rfl
  · rw [count_join (by omega) hy]; omega

end Branch

end LeanK6.Divisibility.RootForms.Refinement.Graft
end
