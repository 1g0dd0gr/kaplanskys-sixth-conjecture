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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.WindowCover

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
open Finset Topology Filter


namespace Windows
open Data.Moving
open Universal
variable {m : ℕ} {R B : Type} [CommRing R] [CommRing B] {T : Tree m}
variable {d : Data m R} {A : Distance m} {i j k : Fin m} {p : Data.Moving d}

abbrev Plane (hm : 2 ≤ m) (h : d.Fits T) : Slot T → Type
  | .input i => {x : R // InputOpen d i (T.marking hm (some i)) x}
  | .output => {x : R // OutputOpen d (T.marking hm none) x}
  | .node N => (Seam.ofTree h N).Chart

variable (hm : 2 ≤ m) (h : d.Fits T) (q : Slot T)

include h in
theorem input (i : Fin m) : Input d i (T.marking hm (some i)) := frame_at h hm (some i)
include h in
theorem output : Output d (T.marking hm none) := frame_at h hm none

def ofPlane : ∀ q : Slot T, Plane hm h q → Data.Moving d
  | .input i, x => ((input hm h i).translate x.val x.property).point
  | .output, x => (output hm h).translate x.val x.property
  | .node _, z => z.point

def push (f : R →+* B) : ∀ q : Slot T, Plane hm h q → Plane hm (h.push f) q
  | .input i, z => ⟨f z.val,z.property.push (input hm h i) f⟩
  | .output, z => ⟨f z.val,z.property.push (output hm h) f⟩
  | .node N, z => by
    let l : Around (Seam.ofTree h N) z.x z.y := ⟨z.outside,z.inside⟩
    exact ⟨f z.x,f z.y,(map_mul f z.x z.y).symm.trans
      ((congrArg f z.product).trans ((Seam.ofTree h N).pull_t f).symm),
      (l.push f).2,(l.push f).1⟩

def describes (p : Data.Moving d) : ∀ q : Slot T, Plane hm h q → Prop
  | .input i, z =>
    let A := T.marking hm (some i)
    p.AffineAt A.a A.b (d.read A.a i A.b + z.val)
  | .output, z =>
    let A := T.marking hm none
    p.ReciprocalAt A.a A.b z.val
  | .node N, z =>
    let A := Seam.ofTree h N
    p.AffineAt A.i A.k z.x ∧ p.ReciprocalAt A.i A.j z.y

theorem accepts (z : Plane hm h q) : describes hm h (ofPlane hm h q z) q z := by
  cases q with
  | input i => exact (input hm h i).translate_at z.val z.property
  | output => exact (output hm h).translate_at z.val z.property
  | node N => exact ⟨z.high,z.low⟩

theorem describes_push (p : Data.Moving d) (z : Plane hm h q)
    (e : describes hm h p q z) (f : R →+* B) :
    describes hm (h.push f) (p.push f) q (push hm h f q z) := by
  cases q with
  | input i =>
    let A := T.marking hm (some i)
    have hp : p.AffineAt A.a A.b (d.read A.a i A.b + z.val) := e
    change f (p.num A.a A.b) = ((d.push f).read A.a i A.b + f z.val) * f (p.den A.a A.b)
    rw [hp,map_mul,map_add,(Data.Reads.push (input hm h i).finite f).read_eq]
  | output =>
    let A := T.marking hm none
    change f (p.den A.a A.b) = f z.val * f (p.num A.a A.b)
    rw [← map_mul]
    exact congrArg f e
  | node N =>
    let A := Seam.ofTree h N
    change f (p.num A.i A.k) = f z.x * f (p.den A.i A.k) ∧
      f (p.den A.i A.j) = f z.y * f (p.num A.i A.j)
    rw [← map_mul,← map_mul]
    exact ⟨congrArg f e.1,congrArg f e.2⟩

theorem determines (p : Data.Moving d) (z : Plane hm h q) (e : describes hm h p q z) :
    p.Same (ofPlane hm h q z) := by
  cases q with
  | input i => exact (input hm h i).unique e z.property
  | output => exact (output hm h).unique e z.property
  | node N => exact z.determines e.1 e.2

theorem plane_natural (z : Plane hm h q) (f : R →+* B) :
    ((ofPlane hm h q z).push f).Same (ofPlane hm (h.push f) q (push hm h f q z)) :=
  determines _ _ _ _ _ (describes_push _ _ _ _ _ (accepts _ _ _ _) _)

theorem test_iff (p : Data.Moving d) :
    IsUnit (test hm p q) ↔ ∃ z : Plane hm h q, describes hm h p q z := by
  cases q with
  | input i =>
    rw [test,input_iff p (input hm h i)]
    exact ⟨fun ⟨x,e,l⟩ => ⟨⟨x,l⟩,e⟩,fun ⟨x,e⟩ => ⟨x.val,e,x.property⟩⟩
  | output =>
    rw [test,output_iff p (output hm h)]
    exact ⟨fun ⟨x,e,l⟩ => ⟨⟨x,l⟩,e⟩,fun ⟨x,e⟩ => ⟨x.val,e,x.property⟩⟩
  | node N =>
    apply (node_iff p h N).trans
    exact ⟨fun ⟨x,y,e,l,r⟩ => ⟨⟨x,y,(Seam.ofTree h N).equation e l,r.2,r.1⟩,e,l⟩,
      fun ⟨z,e,l⟩ => ⟨z.x,z.y,e,l,z.outside,z.inside⟩⟩

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
