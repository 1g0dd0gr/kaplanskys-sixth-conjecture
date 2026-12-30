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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionVertices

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

open Finset
variable {m : ℕ} {K : Type} [Field K]
variable {T : Tree m} {i j k : Fin m}

namespace Positions

variable (x : Positions T K)

open Components

theorem read_formula (h : i ≠ j) (e : k ∈ T.join i j) :
    x.z (T.join i j) k = x.z (T.join i j) i +
      (x.z (T.join i j) j - x.z (T.join i j) i) * Data.Field.screen x.data i j k := by
  have l := Data.Field.finite x.data (i:=i) (j:=j) (k:=k) (by rw [x.domain h]; exact e)
  change x.num i k j = Data.Field.screen x.data i j k * x.den i k j at l
  rw [x.num_at h e,x.den_at h e] at l
  linear_combination l

def a (V : T.Vertex) := x.z V.val (first (x.vertex V))
def b (V : T.Vertex) := x.z V.val (second (x.vertex V))

theorem axis_join (V : T.Vertex) :
    T.join (first (x.vertex V)) (second (x.vertex V)) = V.val :=
  (x.domain (anchors (x.vertex V)).ne).symm.trans (Components.coordinate_domain x.data _)

theorem distinct (V : T.Vertex) : x.a V ≠ x.b V := by
  have h := x.different (T.fork (anchors (x.vertex V)).ne)
  rw [x.axis_join V] at h
  exact h

theorem calibrated {V : T.Vertex} (h : i ∈ V.val) :
    x.z V.val i = x.a V + (x.b V - x.a V) * Components.axisValue x.data (x.vertex V) i := by
  have e := x.read_formula (anchors (x.vertex V)).ne (k:=i) (by rw [x.axis_join V]; exact h)
  rw [x.axis_join V] at e
  exact e

theorem at_attachment (N : T.Node) :
    x.z (T.parent N).val (first N.val) = x.a (T.parent N) +
      (x.b (T.parent N) - x.a (T.parent N)) * Components.attaching x.data (x.edge N) := by
  have h := x.calibrated (V:=T.parent N) ((T.parent_above N).1 (first_mem N.val))
  rw [x.upper N] at h
  exact h

end Positions

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
