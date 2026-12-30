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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsSystem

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

namespace LocalModels

variable {m : ℕ} {hm : 2 ≤ m} {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable {E F : SchemeOver} {u : D ⟶ B} {v : E ⟶ B}

variable (hm : 2 ≤ m)
variable {I : Type*} {U : I → SchemeOver} (t : ∀ i, U i ⟶ B)
variable (cover : ∀ b : B.left, ∃ i, b ∈ Set.range (t i).left)
include cover

theorem pointed_cover [∀ i, Flat (t i).left] [∀ i, LocallyOfFinitePresentation (t i).left]
    (h : ∀ i, PointedAt p s (t i)) : Covered hm p s :=
  fppf t cover (fun i => (h i).chart hm)

theorem pointed_etale [∀ i, Etale (t i).left] (h : ∀ i, PointedAt p s (t i)) :
    Covered hm p s :=
  etale t cover (fun i => (h i).chart hm)

theorem pointed_zariski [∀ i, IsOpenImmersion (t i).left] (h : ∀ i, PointedAt p s (t i)) :
    Covered hm p s :=
  zariski t cover (fun i => (h i).chart hm)

variable [Flat p.left] [LocallyOfFinitePresentation p.left] [IsProper p.left]
variable (sec : ∀ i, s i ≫ p = 𝟙 B)

theorem systems_cover [∀ i, Flat (t i).left] [∀ i, LocallyOfFinitePresentation (t i).left]
    (h : ∀ i, SystemAt sec (t i)) : Covered hm p s :=
  pointed_cover hm t cover (fun i => SystemAt.pointed sec (h i))

theorem systems_etale [∀ i, Etale (t i).left] (h : ∀ i, SystemAt sec (t i)) :
    Covered hm p s :=
  pointed_etale hm t cover (fun i => SystemAt.pointed sec (h i))

theorem systems_zariski [∀ i, IsOpenImmersion (t i).left] (h : ∀ i, SystemAt sec (t i)) :
    Covered hm p s :=
  pointed_zariski hm t cover (fun i => SystemAt.pointed sec (h i))

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
