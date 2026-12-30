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

public import LeanK6.Moduli.RootStacks.Fibers.Parameter

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter


variable {m r : ℕ} {T U : Tree m}
variable {R S : Type} [CommRing R] [CommRing S]
variable {i j k a b : Fin m} {u v w : R}

namespace Data

namespace Moving
open TrivSqZeroExt

variable {d : Data m R} {A B : Distance m} {l : Option (Fin m)}
variable {p q : Infinitesimal d}

def finiteValue {d : Data m R} (p : Moving d) (A : Distance m) :=
  p.num A.a A.b * invUnit (p.den A.a A.b)

def inverseValue {d : Data m R} (p : Moving d) (A : Distance m) :=
  p.den A.a A.b * invUnit (p.num A.a A.b)

theorem AffineAt.value {p : Moving d} (h : p.AffineAt A.a A.b u) :
    p.finiteValue A = u := by
  have e := h.unit A.ne
  rw [finiteValue,h,invUnit,dite_eq_left e,mul_assoc,e.mul_val_inv,mul_one]

theorem ReciprocalAt.value {p : Moving d} (h : p.ReciprocalAt A.a A.b u) :
    p.inverseValue A = u := by
  have e := h.unit A.ne
  rw [inverseValue,h,invUnit,dite_eq_left e,mul_assoc,e.mul_val_inv,mul_one]

namespace Seam

variable (C : Seam d)

def top : Distance m := ⟨C.i,C.k,C.ik⟩
def bottom : Distance m := ⟨C.i,C.j,C.ij⟩

def deform (e : C.t = 0) (u v : R) : (C.pull (inlHom R R)).Chart where
  x := inr u
  y := inr v
  product := by rw [inr_mul_inr,pull_t,e,map_zero]
  inside _ _ := unit_near _ _
  outside _ _ := unit_near _ _

theorem deform_high (e : C.t = 0) (h : d.contains C.top B) (u v : R) :
    ((C.deform e u v).point.finiteValue B).snd = d.slope C.top B * u := by
  have z : (C.deform e u v).point.AffineAt C.top.a C.top.b (inr u) := (C.deform e u v).high
  have f := (transport (dual_contains h) z).value
  have o : (overDual d).origin C.top B = inl (d.origin C.top B) := dual_read_eq h.1
  rw [f,o,dual_slope h,inl_inr,snd_add,snd_inl,snd_inr,zero_add]

theorem deform_low (e : C.t = 0) (h : d.contains B C.bottom) (u v : R) :
    ((C.deform e u v).point.inverseValue B).snd = d.slope B C.bottom * v := by
  have z : (C.deform e u v).point.ReciprocalAt C.bottom.a C.bottom.b (inr v) :=
    (C.deform e u v).low
  have f := (reciprocal_change (dual_contains h) z (by rw [pow_two,inr_mul_inr])).value
  rw [f,dual_slope h,inl_inr,snd_inr]

def normalFactor (B : Seam d) : R :=
  if e : C.t = 0 then
    let p := (C.deform e 1 1).point
    (p.inverseValue B.bottom).snd * (p.finiteValue B.top).snd
  else
    (d.infinityJet C.bottom B.bottom).snd * (d.finiteJet C.top B.top 0).snd

theorem normal_at_node (B : Seam d) (e : C.t = 0) (h : d.contains C.top B.top)
    (g : d.contains B.bottom C.bottom) :
    C.normalFactor B = d.slope B.bottom C.bottom * d.slope C.top B.top := by
  rw [normalFactor,dite_eq_left e]
  dsimp only
  rw [deform_low _ e g,deform_high _ e h,mul_one,mul_one]

end Seam

end Moving

end Data

end LeanK6.Divisibility.RootAlgebra.Ratios
end
