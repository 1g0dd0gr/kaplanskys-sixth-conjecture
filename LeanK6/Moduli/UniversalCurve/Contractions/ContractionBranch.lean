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

namespace Patch

structure Branch (P : Patch m K) (q : P.Needle) where
  component : Component P K
  left : ∀ c, component.u (algebraMap K P.U c) = algebraMap K component.cover.U c
  right : ∀ c, component.v (algebraMap K P.V c) = algebraMap K component.cover.V c
  regular : IsUnit (component.u q.t)

namespace Branch

variable (B : Branch P q)

abbrev Point := Evaluation K B.component.cover.U B.component.cover.V

def includePoint : B.Point → Evaluation K P.U P.V
  | .inl j => .inl (j.comp { __ := B.component.u, commutes' := B.left })
  | .inr j => .inr (j.comp { __ := B.component.v, commutes' := B.right })

theorem eval_constant (z : P.FunctionPair) (hq : z.toPole = q) :
    ∃ b : K, ∀ x : B.Point, (z.eval (B.includePoint x)).Agree (.affine b) := by
  let C := B.component
  have ht : z.t = q.t := congrArg Pole.t hq
  have e : C.cover.l ((↑B.regular.unit⁻¹ : C.cover.U) * C.u z.n) = C.cover.r (C.v z.z) := by
    rw [map_mul,C.glue,ht,← mul_assoc,← map_mul,B.regular.val_inv_mul,map_one,one_mul]
  obtain ⟨b,hn,hv⟩ := C.constants.constants _ _ e
  have hu : C.u z.n = algebraMap K C.cover.U b * C.u z.t := by
    rw [← hn,ht,mul_comm,← mul_assoc,B.regular.mul_val_inv,one_mul]
  refine ⟨b,?_⟩
  intro x
  cases x with
  | inl i =>
    change i (C.u z.n) * 1 = b * i (C.u z.t)
    rw [hu,mul_one,map_mul,i.commutes]
    rfl
  | inr i =>
    change i (C.v z.z) * 1 = b * 1
    rw [hv,i.commutes]
    rfl

theorem normalized (h : P.admissible D q) :
    ∃ z : PLine K, ∀ x : B.Point,
      PLine.mk ((P.chart (z:=(q.pencil P.acyclic).z) h).normalize.act
        ((q.pencil P.acyclic).eval (B.includePoint x))) = z := by
  obtain ⟨b,hb⟩ := B.eval_constant _ (q.pencil_pole P.acyclic)
  exact ⟨_,fun x => PLine.eq.mpr ((P.chart (z:=(q.pencil P.acyclic).z) h).normalize.congr (hb x))⟩

end Branch

end Patch

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
