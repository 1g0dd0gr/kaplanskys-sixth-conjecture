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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionAttachments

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

variable {R K : Type} [CommRing R] [Field K] {m : ℕ}
variable {P : Patch m R} {q : P.Needle} {f : R →+* K} {D : Distance m}

namespace Patch.Median

variable (M : Median P q f)

theorem left_injective (j : M.Point) : Function.Injective M.cover.l := by
  intro u v h
  have e : M.cover.l (u - v) = M.cover.r 0 := by rw [map_sub,h,sub_self,map_zero]
  obtain ⟨b,hb,gb⟩ := M.constants.constants _ _ e
  have k : (0 : K) = b := by
    have a := congrArg j gb
    rw [map_zero,j.commutes] at a
    exact a
  rw [← k,map_zero] at hb
  exact sub_eq_zero.mp hb

theorem near_formula (j : M.Point) {a b : K} (z : P.FunctionPair) (hq : z.toPole = q)
    (e : M.v z.z = algebraMap K M.cover.V a * M.y + algebraMap K M.cover.V b) :
    M.u z.n = M.scale.val * (algebraMap K M.cover.U a + M.x * algebraMap K M.cover.U b) := by
  have ht : z.t = q.t := congrArg Pole.t hq
  apply M.left_injective j
  rw [M.toComponent.glue,e,ht,M.parameter]
  simp only [map_mul,map_add,AlgHom.commutes]
  linear_combination M.cover.l M.scale.val * algebraMap K M.cover.W a * M.inv

theorem mark_formula (z : P.FunctionPair) (hq : z.toPole = q)
    {a b : K} (e : M.v z.z = algebraMap K M.cover.V a * M.y + algebraMap K M.cover.V b)
    {i : Option (Fin m)} {w : M.Point} (h : M.reaches i w) :
    f (P.marks i z.z) = a * w M.y + b := by
  rw [M.value h _ hq,e,map_add,map_mul,w.commutes,w.commutes]
  rfl

end Patch.Median

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
