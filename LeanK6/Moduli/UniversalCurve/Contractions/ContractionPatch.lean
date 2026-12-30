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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionEvaluation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {m : ℕ}

structure Patch (m : ℕ) (R : Type) [CommRing R] where
  U : Type
  V : Type
  W : Type
  [ringU : CommRing U]
  [ringV : CommRing V]
  [ringW : CommRing W]
  [algU : Algebra R U]
  [algV : Algebra R V]
  [algW : Algebra R W]
  l : U →ₐ[R] W
  r : V →ₐ[R] W
  acyclic : Acyclic l r
  marks : Option (Fin m) → (V →ₐ[R] R)
  point : Evaluation R U V

attribute [instance] Patch.ringU Patch.ringV Patch.ringW Patch.algU Patch.algV Patch.algW

namespace Patch

variable (P : Patch m R) {D : Distance m}

def atMark (i : Option (Fin m)) : Patch m R := { P with point := .inr (P.marks i) }

abbrev Needle := Pole P.l

abbrev FunctionPair := Pencil P.l P.r

def separates (D : Distance m) (z : P.V) : Prop :=
  IsUnit (P.marks D.b z - P.marks D.a z) ∧
  IsUnit (P.marks D.b z - P.marks none z) ∧
  IsUnit (P.marks D.a z - P.marks none z)

def chart {z : P.V} (h : P.separates D z) : Chart R D where
  val i := P.marks i z
  unit₀ := h.1
  unit₁ := h.2.1
  unit₂ := h.2.2

def admissible (D : Distance m) (q : P.Needle) : Prop :=
  P.separates D (q.pencil P.acyclic).z

def axis {q : P.Needle} (h : P.admissible D q) : Axis R D :=
  (P.chart (z:=(q.pencil P.acyclic).z) h).axis

def value {q : P.Needle} (h : P.admissible D q) : Homogeneous R :=
  (P.chart (z:=(q.pencil P.acyclic).z) h).normalize.act ((q.pencil P.acyclic).eval P.point)

theorem value_mark {q : P.Needle} (h : P.admissible D q) (i : Option (Fin m)) :
    (P.atMark i).value (D:=D) (q:=q) h = (P.axis h).val i := rfl

end Patch

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
