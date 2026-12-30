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

public import LeanK6.Moduli.MarkedSpheres.Tangent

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
variable {C : Tree m} {S : Cluster m} {A B : Distance m}

def width (A : Distance m) (p : Fin m → ℂ) : ℂ := p A.b - p A.a

theorem width_ne (f : C.Fork S A.a A.b) : A.width (C.point S) ≠ 0 :=
  sub_ne_zero.mpr f.split.symm

def localCoord (k : Option (Fin m)) (A : Distance m) (p : Fin m → ℂ) (z : ℂ) : ℂ :=
  k.elim (A.width p / (z - p A.a)) (fun i => (z - p i) / A.width p)

def reframe (k : Option (Fin m)) (A B : Distance m) (p : Fin m → ℂ) (u : ℂ) : ℂ :=
  k.elim (B.width p * u / (A.width p + (p A.a - p B.a) * u))
    (fun _ => A.width p / B.width p * u)

theorem coordinate_change (k : Option (Fin m)) (A B : Distance m) (p : Fin m → ℂ)
    (h : A.width p ≠ 0) (z : ℂ) (hz : k = none → z ≠ p A.a) :
    reframe k A B p (localCoord k A p z) = localCoord k B p z := by
  cases k with
  | none =>
    have ne := sub_ne_zero.mpr (hz rfl)
    simp only [reframe,localCoord,Option.elim_none]
    rw [show A.width p + (p A.a - p B.a) * (A.width p / (z - p A.a)) =
        (A.width p / (z - p A.a)) * (z - p B.a) by field_simp;ring]
    rw [mul_comm (B.width p),mul_div_mul_left _ _ (div_ne_zero h ne)]
  | some i =>
    simp only [reframe,localCoord,Option.elim_some]
    rw [mul_comm,div_mul_div_cancel₀ h]

theorem reframe_zero (k : Option (Fin m)) (A B : Distance m) (p : Fin m → ℂ) :
    reframe k A B p 0 = 0 := by cases k <;> simp [reframe]

theorem tangent_derivative (k : Option (Fin m)) (a : C.Fork S A.a A.b) (b : C.Fork S B.a B.b) :
    HasDerivAt (reframe k A B (C.point S)) (tangent k A B C.classOf) 0 := by
  let p := C.point S
  cases k with
  | none =>
    rw [tangent,Option.elim_none,affine a b.left b.right]
    have h : A.width p ≠ 0 := width_ne a
    have hd := ((hasDerivAt_id' (0 : ℂ)).const_mul (B.width p)).div
      ((hasDerivAt_const (0 : ℂ) (A.width p)).add
        ((hasDerivAt_id' _).const_mul (p A.a - p B.a))) (by simpa using h)
    simp only [Pi.add_apply,mul_one,mul_zero,zero_mul,add_zero,sub_zero,sq] at hd
    rw [mul_div_mul_right _ _ h] at hd
    exact hd
  | some i =>
    rw [tangent,Option.elim_some,affine b a.left a.right]
    have h := (hasDerivAt_id' (0 : ℂ)).const_mul (A.width p / B.width p)
    rw [mul_one] at h
    exact h

theorem tangent_root_derivative [NeZero r] (k : Option (Fin m)) (a : C.Fork S A.a A.b)
    (b : C.Fork S B.a B.b) {x : Stable m r} (e : forget x = C.classOf) :
    HasDerivAt (reframe k A B (C.point S)) (tangentRoot k A B x ^ r) 0 := by
  have g : Same A B (forget x) := by rw [e];exact (class_locus _ a).trans (class_locus _ b).symm
  have eq : tangentRoot k A B x ^ r = tangent k A B (forget x) := by
    cases k
    · exact g.symm.le.power
    exact g.le.power
  rw [eq,e]
  exact tangent_derivative k a b

end Distance

end LeanK6.Divisibility.Moduli
end
