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

public import LeanK6.Moduli.MarkedSpheres.Junction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

namespace Tree.Axis
variable {C D E : Tree m} {V : C.Node} {W : D.Node} {Y : E.Node}
variable (A : Axis V) (B : Axis W) (L : Axis Y)

def change (q : Curves m) : ℂ :=
  B.low.quotientValue A.low q * A.high.quotientValue B.high q

def multiplier (g : Gauge m r) : Phase r := A.low.factor g / A.high.factor g

variable [NeZero r] {x : Stable m r}

def changeRoot (x : Stable m r) : ℂ :=
  B.low.quotientRoot A.low x * A.high.quotientRoot B.high x

variable (e : V.val.val = W.val.val) (h : forget x ∈ C.locus) (g : forget x ∈ D.locus)

include e h g

theorem change_power : A.changeRoot B x ^ r = A.change B (forget x) := by
  rw [changeRoot,change,mul_pow,(B.low_agree A e.symm g h).le.power,(A.high_le B e h g).power]

theorem change_ne : A.changeRoot B x ≠ 0 :=
  mul_ne_zero (B.low_agree A e.symm g h).nonzero (A.high_agree B e h g).nonzero

theorem change_continuous : ContinuousAt (A.changeRoot B) x :=
  (B.low_agree A e.symm g h).le.continuous.mul (A.high_le B e h g).continuous

theorem change_parameter : B.parameter x = A.changeRoot B x * A.parameter x := by
  rw [A.formula (mem_locus.mp h),B.formula (mem_locus.mp g),changeRoot,
    mul_right_comm,mul_assoc,Distance.chain (A.nested h) (A.high_le B e h g) ,
    Distance.chain (B.low_agree A e.symm g h).le ((A.nested h).trans (A.high_le B e h g))]

theorem change_section : B.normal (forget x) = A.change B (forget x) * A.normal (forget x) := by
  rw [← A.power (mem_locus.mp h),← B.power (mem_locus.mp g),A.change_parameter B e h g,
    mul_pow,A.change_power B e h g]

theorem cocycle (d : W.val.val = Y.val.val) (k : forget x ∈ E.locus) :
    A.changeRoot B x * B.changeRoot L x = A.changeRoot L x := by
  rw [changeRoot,changeRoot,changeRoot,mul_mul_mul_comm,
    mul_comm (B.low.quotientRoot A.low x),
    Distance.chain (L.low_agree B d.symm k g).le (B.low_agree A e.symm g h).le,
    Distance.chain (A.high_le B e h g) (B.high_le L d g k)]

theorem compatible (z : Gauge m r) :
    A.changeRoot B (rotate z x) * (A.multiplier z).val.val =
      (B.multiplier z).val.val * A.changeRoot B x := by
  rw [changeRoot,changeRoot,(B.low_agree A e.symm g h).le.rotate_root,
    (A.high_le B e h g).rotate_root,mul_mul_mul_comm,mul_right_comm]
  congr 1
  change (((B.low.factor z / A.low.factor z) * (A.high.factor z / B.high.factor z) *
    A.multiplier z).val.val) = _
  congr 2
  rw [multiplier,multiplier,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  simp only [mul_assoc,mul_left_comm,mul_comm]
  group

omit e h g in
theorem change_one (x : Stable m r) : A.changeRoot A x = 1 := by
  rw [changeRoot,Distance.unit,Distance.unit,mul_one]

end Tree.Axis

end LeanK6.Divisibility.Moduli
end
