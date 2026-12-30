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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsSignature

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

namespace OrdinaryFamily

variable {U V W : OrdinaryFamily hm} (rigid : ProjectionUnique hm)

def classifier (U : OrdinaryFamily hm) : U.base ⟶ M m :=
  (U.covered.classify rigid).choose.1

def total (U : OrdinaryFamily hm) : U.space ⟶ C m :=
  (U.covered.classify rigid).choose.2

theorem cartesian (U : OrdinaryFamily hm) :
    IsPullback U.projection (U.total rigid) (U.classifier rigid) (Models.projection hm) :=
  (U.covered.classify rigid).choose_spec.1.1

theorem marked (U : OrdinaryFamily hm) (i : Option (Fin m)) :
    U.markings i ≫ U.total rigid = U.classifier rigid ≫ Models.marking hm i :=
  (U.covered.classify rigid).choose_spec.1.2 i

theorem square (g : Map U V) :
    U.classifier rigid = g.base ≫ V.classifier rigid ∧ U.total rigid = g.total ≫ V.total rigid :=
  ProjectionUnique.cartesian_eq hm rigid U.covered.sections _ _ (U.cartesian rigid) (U.marked rigid)
    _ _ (V.cartesian rigid) (V.marked rigid) g.base g.total g.cartesian g.marked

include rigid in
theorem unique (g h : Map U V) (e : g.base = h.base) : g = h := by
  apply Map.ext e
  apply (V.cartesian rigid).hom_ext
  · rw [← g.cartesian.w,← h.cartesian.w,e]
  · rw [← (square rigid g).2,← (square rigid h).2]

def lift (g : U.base ⟶ V.base) (e : U.classifier rigid = g ≫ V.classifier rigid) : Map U V where
  base := g
  total := ((ProjectionUnique.cartesian_iff hm rigid U.covered.sections _ _ (U.cartesian rigid)
    (U.marked rigid) V.covered.sections _ _ (V.cartesian rigid) (V.marked rigid) g).mp e).choose
  cartesian := ((ProjectionUnique.cartesian_iff hm rigid U.covered.sections _ _ (U.cartesian rigid)
    (U.marked rigid) V.covered.sections _ _ (V.cartesian rigid) (V.marked rigid) g).mp e).choose_spec.1.1
  marked := ((ProjectionUnique.cartesian_iff hm rigid U.covered.sections _ _ (U.cartesian rigid)
    (U.marked rigid) V.covered.sections _ _ (V.cartesian rigid) (V.marked rigid) g).mp e).choose_spec.1.2

def toBase (hm : 2 ≤ m) : OrdinaryFamily hm ⥤ SchemeOver where
  obj U := U.base
  map {U V} g := (show Map U V from g).base
  map_id _ := rfl
  map_comp _ _ := rfl

def read : OrdinaryFamily hm ⥤ Over (M m) where
  obj U := Over.mk (U.classifier rigid)
  map {U V} g := Over.homMk (Map.base g) (square rigid g).1.symm
  map_id _ := by apply Over.OverMorphism.ext; rfl
  map_comp _ _ := by apply Over.OverMorphism.ext; rfl

end OrdinaryFamily

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
