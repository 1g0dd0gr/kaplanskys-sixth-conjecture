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

public import LeanK6.LinkInvariants.ProjectionChange.Linear
public import Mathlib.LinearAlgebra.Alternating.Curry

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.StereoChange
open LinkLimit LinkApprox Framing LeanK6.Statements.Links
open Set Filter Topology Function
open scoped Classical
variable {I J C E : Type*} {l : Filter I} {k : Filter J} {a b c d x t u r s : ℝ}
    {n m : ℕ} [NeZero n] [NeZero m] {D : Type}


open Stereo
open scoped ContDiff

def change (S T : Stereo) := T.forward ∘ S.back

def tangent (S T : Stereo) (x : E3) : End3 := (T.push (S.back x)).comp (S.pull x)

variable {S T : Stereo} {v w : E3}

theorem change_inj (p : S.back v ≠ T.pole) (q : S.back w ≠ T.pole)
    (e : change S T v = change S T w) : v = w := by
  have m := congrArg T.back e
  rw [change,comp_apply,comp_apply,T.back_forward (S.unit_back _) p,T.back_forward (S.unit_back _) q] at m
  exact S.injective_back m

theorem change_deriv (p : S.back v ≠ T.pole) :
    HasFDerivAt (change S T) (tangent S T v) v :=
  (T.hasFDerivAt_forward (S.unit_back _) p).comp v (S.hasFDerivAt_back v)

theorem change_smooth (p : S.back v ≠ T.pole) :
    ContinuousAt (tangent S T) v := by
  have h : Continuous S.pull :=
    ((S.smooth_back (m:=1+1)).fderiv_right (m:=1) le_rfl).continuous
  exact ((T.smooth_push (m:=1) (S.unit_back _) p).continuousAt.comp
    (S.hasFDerivAt_back v).continuousAt).clm_comp h.continuousAt

theorem pull_tangent (p : S.back v ≠ T.pole) (w : E3) :
    T.pull (change S T v) (tangent S T v w) = S.pull v w :=
  T.pull_push (S.unit_back _) p (S.pull_tangent _ _)

theorem tangent_inj (p : S.back v ≠ T.pole) : Injective (tangent S T v) := by
  intro x y h
  exact S.injective_pull v ((pull_tangent p x).symm.trans ((congrArg
    (T.pull (change S T v)) h).trans (pull_tangent p y)))

theorem change_jacobian (p : S.back v ≠ T.pole) :
    S.jacobian v = T.jacobian (change S T v) * (tangent S T v).toLinearMap.det := by
  let f := (basis4.det.curryLeft (T.back (change S T v))).compLinearMap
    (T.pull (change S T v)).toLinearMap
  have e : S.jacobian v = f ((tangent S T v).toLinearMap ∘ basis3) := by
    change basis4.det (S.outwardFrame v) =
      basis4.det (Fin.cons (α:=fun _ => E4) (T.back (change S T v))
        (fun i => T.pull (change S T v) (tangent S T v (basis3 i))))
    have g : T.back (change S T v) = S.back v := T.back_forward (S.unit_back _) p
    simp only [g,fun i => pull_tangent p (basis3 i)]
    rfl
  rw [e,AlternatingMap.eq_smul_basis_det basis3 f,smul_apply,basis3.det_comp,
    basis3.det_self,mul_one,smul_eq_mul]
  rfl

theorem positive_change (s : S.Positive) (t : T.Positive) (p : S.back v ≠ T.pole) :
    0 < (tangent S T v).toLinearMap.det := by
  have e := s v
  rw [change_jacobian p] at e
  exact pos_of_mul_pos_right e (t _).le

end LeanK6.Divisibility.StereoChange
end

