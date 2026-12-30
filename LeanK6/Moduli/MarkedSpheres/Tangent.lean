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

public import LeanK6.Moduli.MarkedSpheres.Markings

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
variable (k : Option (Fin m))

def tangent (A B : Distance m) (q : Curves m) : ℂ :=
  k.elim (B.quotientValue A q) (fun _ => A.quotientValue B q)

def tangentFactor (A : Distance m) (z : Gauge m r) : Phase r :=
  k.elim (A.factor z) (fun i => (z.val i i * A.factor z)⁻¹)

variable [NeZero r]

def tangentRoot (A B : Distance m) (x : Stable m r) : ℂ :=
  k.elim (B.quotientRoot A x) (fun _ => A.quotientRoot B x)

variable {k} {A B D : Distance m} {x : Stable m r}
variable (h : A.At (forget x) k) (g : B.At (forget x) k)

theorem tangent_unit (k : Option (Fin m)) (A : Distance m) (x : Stable m r) :
    tangentRoot k A A x = 1 := by cases k <;> exact unit A x

include h g

theorem tangent_nonzero : tangentRoot k A B x ≠ 0 := by
  cases k
  · exact (g.same h).nonzero
  exact (h.same g).nonzero

theorem tangent_power : tangentRoot k A B x ^ r = tangent k A B (forget x) := by
  cases k
  · exact (g.same h).le.power
  exact (h.same g).le.power

theorem tangent_continuous : ContinuousAt (tangentRoot k A B) x := by
  cases k
  · exact (g.same h).le.continuous
  exact (h.same g).le.continuous

theorem tangent_cocycle (d : D.At (forget x) k) :
    tangentRoot k A B x * tangentRoot k B D x = tangentRoot k A D x := by
  cases k
  · rw [mul_comm]
    exact chain (d.same g).le (g.same h).le
  exact chain (h.same g).le (g.same d).le

theorem tangent_equivariant (z : Gauge m r) :
    tangentRoot k A B (rotate z x) * (tangentFactor k A z).val.val =
      (tangentFactor k B z).val.val * tangentRoot k A B x := by
  cases k with
  | none =>
    simp only [tangentRoot,tangentFactor,Option.elim_none,(g.same h).le.rotate_root]
    rw [mul_right_comm]
    exact congrArg (fun t : Phase r => t.val.val * B.quotientRoot A x)
      (div_mul_cancel (B.factor z) (A.factor z))
  | some i =>
    simp only [tangentRoot,tangentFactor,Option.elim_some,(h.same g).le.rotate_root]
    rw [mul_right_comm]
    have e : A.factor z / B.factor z * (z.val i i * A.factor z)⁻¹ = (z.val i i * B.factor z)⁻¹ := by
      rw [div_eq_mul_inv,mul_inv_rev,mul_inv_rev]
      simp only [mul_assoc,mul_left_comm]
      group
    exact congrArg (fun t : Phase r => t.val.val * A.quotientRoot B x) e

end Distance

namespace Tree
variable [NeZero r] {C : Tree m}

theorem tangent_characters (hm : 2 ≤ m) (w : C.Weights r) (k : Option (Fin m)) :
    Distance.tangentFactor k (C.marking hm k) (C.install r w) = (C.roots r hm w).1 k := by
  have e : (C.marking hm k).factor (C.install r w) = w.1 (C.platform hm k) :=
    install_edge w (anchors _)
  cases k with
  | none => rw [outer];exact e
  | some i =>
    rw [marked,Distance.tangentFactor,Option.elim_some,install_frame,e]
    rfl

end Tree

end LeanK6.Divisibility.Moduli
end
