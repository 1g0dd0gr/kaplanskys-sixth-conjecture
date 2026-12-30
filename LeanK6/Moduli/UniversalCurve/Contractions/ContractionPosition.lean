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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionParameters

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

variable {K : Type} [Field K] {m : ℕ} {P : Patch m K} {q : P.Needle} {D : Distance m}

namespace Patch.Parameters

variable (L : Parameters P q D) {a b : K}

def graph (a b : K) : Form K := ⟨0,1,-a,-b⟩

theorem graph_zero {u v : Homogeneous K}
    (h : u.num * v.den = (a * v.num + b * v.den) * u.den) :
    (graph a b).eval u v = 0 := by
  dsimp only [graph,Form.eval]
  linear_combination h

theorem eval_graph (x : L.Point) (z : P.FunctionPair) (hq : z.toPole = q)
    (e : L.median.v z.z = algebraMap K L.median.cover.V a * L.median.y +
      algebraMap K L.median.cover.V b) :
    (graph a b).eval (z.eval (L.includePoint x)) (L.localCoordinate x) = 0 := by
  apply graph_zero
  cases x with
  | inl j =>
    change j (L.median.u z.n) * j L.median.x =
      (a * 1 + b * j L.median.x) * j (L.median.u z.t)
    have ht : z.t = q.t := congrArg Pole.t hq
    rw [L.median.near_formula (L.label none) z hq e,ht,L.median.parameter]
    simp only [map_mul,map_add,j.commutes]
    change j L.median.scale.val * (a + j L.median.x * b) * j L.median.x = _
    ring
  | inr j =>
    change j (L.median.v z.z) * 1 = (a * j L.median.y + b * 1) * 1
    rw [e,map_add,map_mul,j.commutes,j.commutes,mul_one,mul_one,mul_one]
    rfl

theorem normalized (x : L.Point) :
    PLine.mk ((P.chart (z:=(q.pencil P.acyclic).z) L.admissible).normalize.act
      ((q.pencil P.acyclic).eval (L.includePoint x))) = L.position x := by
  let z := q.pencil P.acyclic
  have hq : z.toPole = q := q.pencil_pole P.acyclic
  obtain ⟨a,b,_,e⟩ := L.median.affine z hq
  have g : (graph a b).Primitive := ⟨0,1,0,0,by simp [graph]⟩
  apply PLine.eq.mpr
  apply Axis.Linked.unique (x:=(P.axis L.admissible)) (y:=L.chart.axis)
  apply Chart.linked g _ (L.eval_graph x z hq e)
  intro i
  apply graph_zero
  change P.marks i z.z * 1 = (a * L.label i L.median.y + b * 1) * 1
  rw [mul_one,mul_one,mul_one]
  exact L.median.mark_formula z hq e (L.attached i)

end Patch.Parameters

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
