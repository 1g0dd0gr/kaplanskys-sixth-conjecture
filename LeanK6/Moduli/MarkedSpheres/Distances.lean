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

public import LeanK6.Moduli.MarkedSpheres.Parameter

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

structure Distance (m : ℕ) where
  a : Fin m
  b : Fin m
  ne : a ≠ b

namespace Distance

variable [NeZero r] {x : Stable m r} {A B D : Distance m}

def locus (A : Distance m) (q : Curves m) := support q.coords A.a A.b

def Inside (A B : Distance m) (q : Curves m) : Prop := A.locus q ⊆ B.locus q

def Same (A B : Distance m) (q : Curves m) : Prop := A.locus q = B.locus q

def origin (A : Distance m) (u : Roots m r) := Tree.orientationRoot r A.a A.b * u.w A.a A.b

theorem nonzero (A : Distance m) (u : Roots m r) : A.origin u ≠ 0 :=
  mul_ne_zero (Tree.orientation_ne r A.a A.b) (u.ne _ _ A.ne)

theorem origin_pow (A : Distance m) (u : Roots m r) :
    A.origin u ^ r = u.confVal A.b - u.confVal A.a := by
  rw [origin,mul_pow,Tree.orientation_pow,signed_pow]

def quotientRoot (A B : Distance m) (x : Stable m r) : ℂ :=
  Tree.orientationRoot r A.a A.b / Tree.orientationRoot r B.a B.b *
    rootRate x B.a B.b A.a A.b

def quotientValue (A B : Distance m) (q : Curves m) : ℂ :=
  value (q.coords B.a A.b B.b) - value (q.coords B.a A.a B.b)

theorem fork (A : Distance m) (x : Stable m r) : (reconstruct x).Fork (A.locus (forget x)) A.a A.b := by
  unfold locus
  rw [coords_forget,← reconstruct_coord x,((reconstruct x).fork A.ne).domain]
  exact (reconstruct x).fork A.ne

theorem Inside.limit (h : A.Inside B (forget x)) :
    Tendsto (fun u : Roots m r => A.origin u / B.origin u) (stalk x) (𝓝 (A.quotientRoot B x)) := by
  have e := rate_limit (reconstruct_coord x).symm (B.fork x) (h (A.fork x).left) (h (A.fork x).right)
  exact (e.const_mul _).congr fun u => by rw [origin,origin,div_mul_div_comm]

theorem Inside.power (h : A.Inside B (forget x)) :
    A.quotientRoot B x ^ r = A.quotientValue B (forget x) := by
  have f := B.fork x
  have e := rate_power (reconstruct_coord x).symm f (h (A.fork x).left) (h (A.fork x).right)
  rw [quotientRoot,mul_pow,div_pow,Tree.orientation_pow,Tree.orientation_pow,e,
    quotientValue,coords_forget,← reconstruct_coord x,f.finite (h (A.fork x).left),
    f.finite (h (A.fork x).right),value_coe,value_coe]

theorem unit (A : Distance m) (x : Stable m r) : A.quotientRoot A x = 1 := by
  have h : Inside A A (forget x) := Subset.refl _
  exact tendsto_nhds_unique_of_eventuallyEq h.limit tendsto_const_nhds
    (Eventually.of_forall fun u => div_self (A.nonzero u))

theorem chain (h : Inside A B (forget x)) (k : Inside B D (forget x)) :
    A.quotientRoot B x * B.quotientRoot D x = A.quotientRoot D x := by
  have t : Inside A D (forget x) := Subset.trans h k
  exact tendsto_nhds_unique_of_eventuallyEq (h.limit.mul k.limit) t.limit
    (Eventually.of_forall fun u => div_mul_div_cancel₀ (B.nonzero u))

theorem Same.nonzero (h : Same A B (forget x)) : A.quotientRoot B x ≠ 0 := by
  have e := chain (x:=x) (A:=A) (B:=B) (D:=A) (Eq.subset h) (Eq.subset (Eq.symm h))
  rw [unit] at e
  exact left_ne_zero_of_mul_eq_one e

end Distance

end LeanK6.Divisibility.Moduli
end
