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

public import LeanK6.Moduli.UniversalCurve.Deformations.VelocityTree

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

open Universal ProjectiveLine Components Geometry

variable {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]
variable {m : ℕ} (hm : 2 ≤ m) (d : Data m K) (D : Distance m)


theorem projection_mark (i : Option (Fin m)) :
    FamilyOf.mark (X:=spec K) hm d i ≫ FamilyOf.projectTo (X:=spec K) hm d D.ne =
      Geometry.constant (Components.eval D.ne (sectionAt d (RingHom.id K) i)) := by
  rw [← indexed_mark hm d i,indexed_apply,FamilyOf.project_at]
  rfl

theorem projection_zero :
    FamilyOf.mark (X:=spec K) hm d (some D.a) ≫ FamilyOf.projectTo (X:=spec K) hm d D.ne =
      Geometry.constant (Universal.parameter false (0:K)) := by
  rw [projection_mark,eval_label d (RingHom.id K) D.ne (Data.Field.screen_zero d D.a D.b).1,
    (Data.Field.screen_zero d D.a D.b).2,map_zero]
  rfl

theorem projection_one :
    FamilyOf.mark (X:=spec K) hm d (some D.b) ≫ FamilyOf.projectTo (X:=spec K) hm d D.ne =
      Geometry.constant (Universal.parameter false (1:K)) := by
  rw [projection_mark,eval_label d (RingHom.id K) D.ne (Data.Field.screen_one d D.ne).1,
    (Data.Field.screen_one d D.ne).2,map_one]
  rfl

theorem projection_infinity :
    FamilyOf.mark (X:=spec K) hm d none ≫ FamilyOf.projectTo (X:=spec K) hm d D.ne =
      Geometry.constant (Universal.parameter true (0:K)) := by
  rw [projection_mark,eval_no_label d (RingHom.id K) D.ne]
  rfl

variable (v : Velocity (K:=K) (FamilyOf.projectTo (X:=spec K) hm d D.ne))

theorem vanish (h : ∀ i, i = some D.a ∨ i = some D.b ∨ i = none →
    ∀ b (z : K) (e : FamilyOf.mark (X:=spec K) hm d i ≫ FamilyOf.projectTo (X:=spec K) hm d D.ne =
      (ofPair (𝟙 (spec K)) (Universal.parameter b z)).val),
      v.value (𝟙 (spec K)) (FamilyOf.mark (X:=spec K) hm d i) b z e = 0)
    (u : space (spec K) ⟶ FamilyOf.curve (X:=spec K) hm d) (b : Bool) (z : K)
    (e : u ≫ FamilyOf.projectTo (X:=spec K) hm d D.ne = (ofPair (𝟙 (spec K)) (Universal.parameter b z)).val) :
    v.value (𝟙 (spec K)) u b z e = 0 := by
  have e0 := projection_zero hm d D
  have e1 := projection_one hm d D
  have ei := projection_infinity hm d D
  have h0 := (agrees_at hm d D v _ false 0 e0).symm.trans (h _ (.inl rfl) false 0 e0)
  have h1 := (agrees_at hm d D v _ false 1 e1).symm.trans (h _ (.inr (.inl rfl)) false 1 e1)
  have hi := (agrees_at hm d D v _ true 0 ei).symm.trans (h _ (.inr (.inr rfl)) true 0 ei)
  exact (agrees_at hm d D v u b z e).trans (v.onSection_zero _ _ h0 h1 hi b z)

end Models.Velocity

end LeanK6.Divisibility.RootAlgebra.Ratios
end
