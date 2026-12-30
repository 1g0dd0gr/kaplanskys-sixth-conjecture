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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.TestLines

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models

variable {X Y Z W : Site} {F : Siteᵒᵖ ⥤ Type 1}


open Universal AlgebraicGeometry

variable {A B D : SchemeOver}

open Components Change
variable {m : ℕ} {K : Type} [Field K] [Algebra ℂ K]
variable {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable {t : space (spec K) ⟶ B}
namespace TestLines
variable (L : TestLines p t m) (C : Contraction.System p s)

variable [IsAlgClosed K] (hm : 2 ≤ m)
variable (d : Data m K) (e : C.comparison.base t = global (S:=spec K) d)
variable (h : L.Splits C)

include e

theorem read_point (E : Distance m) (z : PLine K) (D : Distance m) (y : PLine K)
    (q : L.Reads C E z D y) :
    ∃ w : Data.Curve d, C.comparison.moving (L.point E z) = (embed (S:=spec K) d w).val ∧
      Components.eval D.ne w = y := by
  obtain ⟨a⟩ := Classification.selected C (L.point E z)
  obtain ⟨w,t,k⟩ := a.evaluation (d:=d) (by rw [L.over,e])
  obtain ⟨x,b,l,r⟩ := q
  exact ⟨w,t,(k D).trans ((PLine.eq.mpr (C.linked (a.ok D) l).unique).trans r)⟩

theorem coordinate (E : Distance m) (z : PLine K) (D : Distance m) (y : PLine K)
    (q : L.Reads C E z D y) :
    (L.lift E z ≫ C.comparison.onChange hm t d e) ≫
      FamilyOf.projectTo (X:=spec K) hm d D.ne = Geometry.constant y := by
  obtain ⟨w,k,r⟩ := L.read_point C d e E z D y q
  rw [C.comparison.onChange_point hm t d e _ (L.lift_base E z) w k]
  rw [FamilyOf.project_at (X:=spec K) hm d D.ne (𝟙 (spec K)) w]
  exact congrArg Geometry.constant r

open Geometry

theorem evaluated (E : Distance m) (z : PLine K) (D : Distance m) (y : PLine K)
    (q : L.Reads C E z D y) :
    (FamilyOf.projectTo (X:=spec K) hm d D.ne).left
      ((C.comparison.onChange hm t d e).left ((L.map E).left (pt z))) = pt y :=
  congrArg (fun a : space (spec K) ⟶ ProjectiveLine.line (spec K) =>
    a.left (IsLocalRing.closedPoint K)) (L.coordinate C hm d e E z D y q)

end TestLines

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
