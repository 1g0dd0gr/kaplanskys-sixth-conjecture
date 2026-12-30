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

public import LeanK6.Moduli.UniversalCurve.Fibers.ChangedPoint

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
variable {p : A ⟶ B} {t : space (spec K) ⟶ B} {d : Data m K}

structure PresentedFiber (p : A ⟶ B) (t : space (spec K) ⟶ B) (d : Data m K) where
  reduced : AlgebraicGeometry.IsReduced (Change.source p t).left
  connected : PreconnectedSpace (Change.source p t).left
  lines : Geometry.Lines d (toBase p t).left

namespace PresentedFiber

variable (L : PresentedFiber p t d) (V : Vtx d) (z : PLine K)

def here : space (spec K) ⟶ Change.source p t :=
  Change.sectionOf p t ((Geometry.constant z).left ≫ L.lines.map V)
    (by rw [Category.assoc,L.lines.base,Geometry.constant_over])

theorem here_base : L.here V z ≫ toBase p t = 𝟙 _ :=
  Change.sectionOf_base p t _ _

def point : space (spec K) ⟶ A := L.here V z ≫ original p t

theorem over : L.point V z ≫ p = t := by
  rw [point,Category.assoc,square,← Category.assoc,here_base,Category.id_comp]

def Reads (R : Comparison m p) : Prop :=
  ∀ (V : Vtx d) (z : PLine K), ∃ w : Data.Curve d,
    R.moving (L.point V z) = (embed (S:=spec K) d w).val ∧
      Components.eval (anchors V).ne w = z

variable (R : Comparison m p) (hm : 2 ≤ m) (e : R.base t = global (S:=spec K) d)

theorem axis (h : L.Reads R) :
    (Geometry.screen hm d V).left
      ((R.onChange hm t d e).left (L.lines.map V (Geometry.pt z))) = Geometry.pt z := by
  obtain ⟨w,k,s⟩ := h V z
  exact congrArg (fun g : space (spec K) ⟶ ProjectiveLine.line (spec K) =>
    g.left (IsLocalRing.closedPoint K))
    (R.axis_value hm t d e (L.here V z) (L.here_base V z) w k V z s)

theorem isIso [IsAlgClosed K] [IsProper p.left] (h : L.Reads R) :
    IsIso (R.onChange hm t d e).left := by
  have := L.reduced
  have := L.connected
  have := Change.proper p t
  exact Geometry.recognize hm d L.lines (R.onChange hm t d e).left
    (congrArg (fun g : Change.source p t ⟶ space (spec K) => g.left) (R.onChange_base hm t d e))
    (fun V z => L.axis V z R hm e h)

end PresentedFiber

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
