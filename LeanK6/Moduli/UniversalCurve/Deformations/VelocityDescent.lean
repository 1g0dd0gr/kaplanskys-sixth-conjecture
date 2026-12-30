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

public import LeanK6.Moduli.UniversalCurve.Deformations.VelocityLine

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models.Velocity

open Universal ProjectiveLine

variable {K : Type} [Field K] [Algebra ℂ K]

section Descent

variable {A : SchemeOver} {F : A ⟶ line (spec K)} (v : Velocity F)
    (c : line (spec K) ⟶ A) (hc : c ≫ F = 𝟙 _)

def Agrees (u : space (spec K) ⟶ A) : Prop :=
  ∀ (b : Bool) (z : K) (h : u ≫ F = Geometry.constant (Universal.parameter b z)),
    v.atPoint u b z h = v.onSection c hc b z

theorem agrees_fixed (u : space (spec K) ⟶ A) (k : (u ≫ F) ≫ c = u) :
    v.Agrees c hc u := by
  intro b z h
  rw [h] at k
  exact v.value_eq h (through c hc b z) rfl k.symm rfl

theorem agrees_on (l : line (spec K) ⟶ A) (hl : (l ≫ F) ≫ c = l) (x : PLine K) :
    v.Agrees c hc (Geometry.constant x ≫ l) := by
  apply v.agrees_fixed
  rw [Category.assoc,Category.assoc,← Category.assoc l,hl]

theorem agrees_collapsed [Infinite K] (l : line (spec K) ⟶ A)
    (k : ∃ w : PLine K, l ≫ F = proj (spec K) ≫ Geometry.constant w)
    (x y : PLine K) (a : v.Agrees c hc (Geometry.constant x ≫ l)) :
    v.Agrees c hc (Geometry.constant y ≫ l) := by
  intro b z h
  obtain ⟨w,hw⟩ := k
  have g : l ≫ F = proj (spec K) ≫ Geometry.constant (Universal.parameter b z) := by
    rw [Category.assoc,hw,← Category.assoc,Geometry.constant_base,Category.id_comp] at h
    rw [hw,h]
  exact (v.along_same l b z g y x).trans (a b z (on_line l b z g x))

end Descent

end Models.Velocity

end LeanK6.Divisibility.RootAlgebra.Ratios
end
