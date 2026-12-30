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

public import LeanK6.Moduli.UniversalCurve.Representability.Fractional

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

namespace Change

variable (K : Type) [Field K]

def identity : Change K := ⟨1,0,0,1,by simp⟩

theorem act_identity (z : PLine K) : FractionalLinear.act (identity K) z = z := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep z
  apply PLine.eq.mpr
  simp [Homogeneous.Agree,act,identity]

variable {K}

theorem pole {M : Change K} {x : K} : FractionalLinear.act M (PLine.affine x) = PLine.infinity ↔
    M.c * x + M.d = 0 := by
  rw [PLine.affine,PLine.infinity,FractionalLinear.act_mk,PLine.eq,Homogeneous.agree_infinity]
  simp [act,Homogeneous.affine]

theorem normalize_output (z : PLine K) :
    ∃ M : Change K, FractionalLinear.act M z = PLine.infinity ∧
      (FractionalLinear.act M (PLine.affine 0) = PLine.affine 0 ∨
       FractionalLinear.act M PLine.infinity = PLine.affine 0) ∧
      (FractionalLinear.act M (PLine.affine 1) = PLine.affine 1 ∨
       FractionalLinear.act M PLine.infinity = PLine.affine 1) := by
  rcases PLine.cases z with ⟨x,rfl⟩|rfl
  · by_cases h : x = 0
    · subst x
      let M : Change K := ⟨0,1,1,0,by simp⟩
      exact ⟨M,pole.mpr (by simp [M]),.inr ((FractionalLinear.infinity M).mpr (by simp [M])),
        .inl ((FractionalLinear.affine M).mpr (by simp [M]))⟩
    let M : Change K := ⟨1,0,1,-x,by simpa using (isUnit_iff_ne_zero.mpr h)⟩
    exact ⟨M,pole.mpr (by simp [M]),.inl ((FractionalLinear.affine M).mpr (by simp [M])),
      .inr ((FractionalLinear.infinity M).mpr (by simp [M]))⟩
  exact ⟨identity K,act_identity _ _,.inl (act_identity _ _),.inl (act_identity _ _)⟩

end Change

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
