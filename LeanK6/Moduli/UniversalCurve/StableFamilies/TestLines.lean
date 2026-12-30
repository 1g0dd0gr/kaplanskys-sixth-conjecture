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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.ReadCriterion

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

structure TestLines (p : A ⟶ B) (t : space (spec K) ⟶ B) (m : ℕ) where
  reduced : AlgebraicGeometry.IsReduced (Change.source p t).left
  connected : PreconnectedSpace (Change.source p t).left
  map : Distance m → (ProjectiveLine.line (spec K) ⟶ Change.source p t)
  base : ∀ D, map D ≫ Change.toBase p t = ProjectiveLine.proj (spec K)
  cover : ∀ x, ∃ D, x ∈ Set.range (map D).left

namespace TestLines

variable (L : TestLines p t m) (C : Contraction.System p s)

def lift (D : Distance m) (z : PLine K) :=
  Geometry.constant z ≫ L.map D

def point (D : Distance m) (z : PLine K) :=
  L.lift D z ≫ Change.original p t

theorem lift_base (D : Distance m) (z : PLine K) :
    L.lift D z ≫ Change.toBase p t = 𝟙 _ := by
  rw [lift,Category.assoc,L.base,Geometry.constant_base]

theorem over (D : Distance m) (z : PLine K) :
    L.point D z ≫ p = t := by
  rw [point,Category.assoc,Change.square,← Category.assoc,lift_base,Category.id_comp]

def Reads (E : Distance m) (z : PLine K) (D : Distance m) (y : PLine K) : Prop :=
  ∃ (x : Contraction.Axis K D) (w : Homogeneous K),
    C.allows (L.point E z) x w ∧ PLine.mk w = y

def Splits : Prop :=
  (∀ D z, L.Reads C D z D z) ∧
    (∀ D E, ¬ Set.range (L.map E).left ⊆ Set.range (L.map D).left →
      ∃ y, ∀ z, L.Reads C E z D y)

end TestLines

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
