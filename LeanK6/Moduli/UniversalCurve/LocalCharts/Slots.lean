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

public import LeanK6.Moduli.UniversalCurve.Representability.MarkingChange
public import LeanK6.Moduli.RootStacks.Ratios.JetMarking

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

theorem frame_at (h : d.Fits T) (hm : 2 ≤ m) : d.Frames hm T := by
  intro l
  cases l with
  | none =>
    intro i
    exact h.finite (anchors (T.top hm)) (mem_univ i)
  | some k =>
    let V := T.leaf hm k
    constructor
    · exact h.finite (anchors V) (T.mem_leaf hm k)
    intro j e
    let U : T.Vertex := ⟨T.join k j,(T.fork e).vertex⟩
    have l : V.val ⊆ T.join k j := T.leaf_le hm (V:=U) (T.fork e).left
    exact ⟨h.finite (V:=U) (T.fork e) (l (anchors V).left),
      h.finite (V:=U) (T.fork e) (l (anchors V).right)⟩

def gap (p : Data.Moving d) (i j : Fin m) : R := p.den i j - p.num i j

def wedge (p : Data.Moving d) (i j k : Fin m) : R :=
  d.den i k j * p.num i j - d.num i k j * p.den i j

theorem gap_iff {x : R} (h : p.AffineAt i j x) (e : i ≠ j) :
    IsUnit (gap p i j) ↔ IsUnit (1 - x) := by
  have l : gap p i j = (1 - x) * p.den i j := by rw [gap,h,sub_mul,one_mul]
  rw [l,IsUnit.mul_iff,and_iff_left (h.unit e)]

theorem wedge_iff {x : R} (h : p.ReciprocalAt i j x) (e : i ≠ j)
    (g : d.Reads i k j (d.read i k j)) :
    IsUnit (wedge p i j k) ↔ IsUnit (1 - d.read i k j * x) := by
  have l : wedge p i j k = (1 - d.read i k j * x) * (d.den i k j * p.num i j) := by
    rw [wedge,h,g]
    ring
  rw [l,IsUnit.mul_iff,and_iff_left (g.unit.mul (h.unit e))]

theorem finite_iff (p : Data.Moving d) (h : i ≠ j) :
    IsUnit (p.den i j) ↔ ∃ x : R, p.AffineAt i j x := by
  constructor
  · intro e
    exact ⟨p.num i j * (↑e.unit⁻¹ : R),by rw [AffineAt,mul_assoc,e.val_inv_mul,mul_one]⟩
  · rintro ⟨x,e⟩
    exact e.unit h

theorem reciprocal_iff (p : Data.Moving d) (h : i ≠ j) :
    IsUnit (p.num i j) ↔ ∃ x : R, p.ReciprocalAt i j x := by
  constructor
  · intro e
    exact ⟨p.den i j * (↑e.unit⁻¹ : R),by rw [ReciprocalAt,mul_assoc,e.val_inv_mul,mul_one]⟩
  · rintro ⟨x,e⟩
    exact e.unit h

inductive Slot (T : Tree m)
  | input (k : Fin m)
  | output
  | node (N : T.Node)

def inputTest (p : Data.Moving d) (i : Fin m) (A : Distance m) : R :=
  p.den A.a A.b * ∏ j : {j : Fin m // i ≠ j}, gap p i j.val

def outputTest (p : Data.Moving d) (A : Distance m) : R :=
  p.num A.a A.b * ∏ k, wedge p A.a A.b k

def nodeTest (p : Data.Moving d) (N : T.Node) : R :=
  let Y := axis N
  (p.den Y.i Y.k * p.num Y.i Y.j) *
  ((∏ k : {k : Fin m // k ∉ N.val.val}, gap p Y.i k.val) *
    (∏ k ∈ N.val.val, wedge p Y.i Y.j k))

def test (hm : 2 ≤ m) (p : Data.Moving d) : Slot T → R
  | .input i => inputTest p i (T.marking hm (some i))
  | .output => outputTest p (T.marking hm none)
  | .node N => nodeTest p N

theorem test_push (hm : 2 ≤ m) (p : Data.Moving d) (f : R →+* B) (q : Slot T) :
    test hm (p.push f) q = f (test hm p q) := by
  cases q <;> simp only [test,inputTest,outputTest,nodeTest,wedge,gap,
    Data.Moving.push,Data.push,map_prod,map_mul,map_sub]

end Windows

end LeanK6.Divisibility.RootAlgebra.Ratios
end
