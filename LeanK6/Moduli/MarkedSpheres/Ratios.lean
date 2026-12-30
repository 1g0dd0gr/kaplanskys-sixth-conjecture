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

public import LeanK6.Moduli.MarkedSpheres.RateChange

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Distance
variable [NeZero r] {x : Stable m r} {A B D : Distance m}

theorem Inside.continuous (h : A.Inside B (forget x)) : ContinuousAt (A.quotientRoot B) x := by
  apply continuousAt_const.mul
  rcases h.reduction with ⟨ne,v,u⟩|⟨ne,v,u⟩
  · exact continuous_rate ne v u
  exact (continuous_rate ne v u).congr (Eventually.of_forall fun y => rate_flip y _ _ _ _)

def factor (A : Distance m) (g : Gauge m r) : Phase r := g.val A.a A.b

theorem Inside.rotate_root (h : A.Inside B (forget x)) (g : Gauge m r) :
    A.quotientRoot B (rotate g x) =
      (A.factor g / B.factor g).val.val * A.quotientRoot B x := by
  have e : rootRate (rotate g x) B.a B.b A.a A.b =
      (A.factor g / B.factor g).val.val * rootRate x B.a B.b A.a A.b := by
    change _ = ((A.factor g).val / (B.factor g).val : ℂˣ).val * _
    rw [Units.val_div_eq_div_val]
    rcases h.reduction with ⟨ne,v,u⟩|⟨ne,v,u⟩
    · exact rotate_rate g ne v u
    rw [rate_flip,rate_flip x,rotate_rate g ne v u,g.property B.b B.a]
    rfl
  rw [quotientRoot,quotientRoot,e,mul_left_comm]

theorem class_locus (C : Tree m) {S : Cluster m} (f : C.Fork S A.a A.b) :
    A.locus C.classOf = S := f.domain

theorem transport {q : Curves m} (e : forget x = q) (h : Inside A B q) :
    A.quotientRoot B x ^ r = A.quotientValue B q := by
  subst q
  exact h.power

theorem quotientValue_self (q : Curves m) (A : Distance m) : A.quotientValue A q = 1 := by
  obtain ⟨y,rfl⟩ := forget_surjective 1 q
  have h : Inside A A (forget y) := Subset.refl _
  rw [← h.power,unit,one_pow]

theorem trans {q : Curves m} (h : Inside A B q) (k : Inside B D q) :
    A.quotientValue B q * B.quotientValue D q = A.quotientValue D q := by
  obtain ⟨y,rfl⟩ := forget_surjective 1 q
  have l : Inside A D (forget y) := Subset.trans h k
  rw [← h.power,← k.power,← l.power,← mul_pow,chain h k]

theorem value_ne {q : Curves m} (h : Same A B q) : A.quotientValue B q ≠ 0 :=
  left_ne_zero_of_mul_eq_one
    ((trans (q:=q) (A:=A) (B:=B) (D:=A) (Eq.subset h) (Eq.subset (Eq.symm h))).trans
      (quotientValue_self q A))

theorem affine {C : Tree m} {S : Cluster m} (f : C.Fork S B.a B.b)
    (ha : A.a ∈ S) (hb : A.b ∈ S) :
    A.quotientValue B C.classOf =
      (C.point S A.b - C.point S A.a) / (C.point S B.b - C.point S B.a) := by
  change value (C.coord _ _ _) - value (C.coord _ _ _) = _
  rw [f.finite ha,f.finite hb,value_coe,value_coe,normalize,normalize,← sub_div,
    sub_sub_sub_cancel_right]

end Distance

end LeanK6.Divisibility.Moduli
end
