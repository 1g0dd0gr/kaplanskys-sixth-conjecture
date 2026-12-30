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

public import LeanK6.Moduli.MarkedSpheres.Cocycle

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

abbrev Index (m : ℕ) := Option (Fin m) ⊕ Cut m

def sectionAt (C : Tree m) (q : Curves m) (k : Index m) : ℂ :=
  k.elim (fun _ => 0) (fun S => S.parameter C q)

def changeAt (hm : 2 ≤ m) (C D : Tree m) (q : Curves m) (k : Index m) : ℂ :=
  k.elim (fun i => Distance.tangent i (C.marking hm i) (D.marking hm i) q)
    (fun S => S.transition C D q)

def weightAt (hm : 2 ≤ m) (C : Tree m) (z : Gauge m r) (k : Index m) : Phase r :=
  k.elim (fun i => Distance.tangentFactor i (C.marking hm i) z) (fun S => S.factor C z)

variable [NeZero r] (hm : 2 ≤ m) {C D E : Tree m} {x : Stable m r}

def localRoot (C : Tree m) (x : Stable m r) (k : Index m) : ℂ :=
  k.elim (fun _ => 0) (fun S => S.sectionRoot C x)

def rescale (hm : 2 ≤ m) (C D : Tree m) (x : Stable m r) (k : Index m) : ℂ :=
  k.elim (fun i => Distance.tangentRoot i (C.marking hm i) (D.marking hm i) x)
    (fun S => S.transitionRoot C D x)

theorem local_power (h : x ∈ C.vicinity) (k : Index m) :
    localRoot C x k ^ r = sectionAt C (forget x) k := by
  rcases k with i|S
  · exact zero_pow (NeZero.ne r)
  exact S.section_power h

theorem local_continuous (h : x ∈ C.vicinity) (k : Index m) :
    ContinuousAt (fun y => localRoot C y k) x := by
  rcases k with i|S
  · exact continuousAt_const
  exact S.section_continuous h

theorem local_rotate (h : x ∈ C.vicinity) (z : Gauge m r) (k : Index m) :
    localRoot C (rotate z x) k = (weightAt hm C z k).val.val * localRoot C x k := by
  rcases k with i|S
  · exact (mul_zero _).symm
  exact S.rotate_root h z

omit [NeZero r]

theorem weight_one (C : Tree m) (k : Index m) : weightAt hm C (1 : Gauge m r) k = 1 := by
  rcases k with (_|i)|S
  · rfl
  · change ((1:Phase r) * 1)⁻¹ = _
    simp
  change S.factor C 1 = _
  unfold Cut.factor
  split
  · change (1 : Phase r) / 1 = 1
    rw [div_one]
  rfl

theorem weight_mul (C : Tree m) (z w : Gauge m r) (k : Index m) :
    weightAt hm C (z*w) k = weightAt hm C z k * weightAt hm C w k := by
  rcases k with (_|i)|S
  · rfl
  · let A := C.marking hm (some i)
    change (z.val i i * w.val i i * (A.factor z * A.factor w))⁻¹ =
      (z.val i i * A.factor z)⁻¹ * (w.val i i * A.factor w)⁻¹
    rw [mul_mul_mul_comm,mul_inv_rev,mul_comm]
  change S.factor C (z*w) = S.factor C z * S.factor C w
  unfold Cut.factor
  split
  · rename_i h
    let A := Tree.axis (Cut.strand S h)
    change A.low.factor z * A.low.factor w / (A.high.factor z * A.high.factor w) =
      A.low.factor z / A.high.factor z * (A.low.factor w / A.high.factor w)
    rw [div_mul_div_comm]
  exact (one_mul _).symm

end LeanK6.Divisibility.Moduli
end
