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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsClassifying
public import LeanK6.Moduli.UniversalCurve.Components.PointedEquivalence

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 340000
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

def forget (hm : 2 ≤ m) (T : Pointed m B) : OrdinaryFamily hm where
  base := B
  space := T.A
  projection := T.p
  markings := T.s
  covered := Covered.of_cartesian hm T.isSection _ _ (T.cartesian hm) (T.marked hm)

theorem forget_classifier (T : Pointed m B) :
    (forget hm T).classifier rigid = T.base hm ∧ (forget hm T).total rigid = T.total hm :=
  ProjectionUnique.unique_family hm rigid T.isSection _ _ ((forget hm T).cartesian rigid)
    ((forget hm T).marked rigid) _ _ (T.cartesian hm) (T.marked hm)

def pull (hm : 2 ≤ m) (x : Over (M m)) : OrdinaryFamily hm :=
  forget hm ((Pointed.equivalence m hm x.left).inverse.obj ⟨x.hom⟩)

theorem pull_value (x : Over (M m)) :
    (pull hm x).classifier rigid = x.hom :=
  (forget_classifier rigid _).1.trans (Pointed.inverse_base hm ⟨x.hom⟩)

def restore : Over (M m) ⥤ OrdinaryFamily hm where
  obj := pull hm
  map {x y} g := lift (U:=pull hm x) (V:=pull hm y) rigid g.left (by
    rw [(pull_value rigid x),(pull_value rigid y),Over.w])
  map_id _ := unique rigid _ _ rfl
  map_comp _ _ := unique rigid _ _ rfl

def unit (U : OrdinaryFamily hm) : U ≅ pull hm (Over.mk (U.classifier rigid)) := by
  let V := pull hm (Over.mk (U.classifier rigid))
  have h : V.classifier rigid = U.classifier rigid :=
    (pull_value rigid (Over.mk (U.classifier rigid)))
  exact {
    hom := lift (U:=U) (V:=V) rigid (𝟙 _) (by rw [Category.id_comp,h])
    inv := lift (U:=V) (V:=U) rigid (𝟙 _) (by rw [Category.id_comp,h])
    hom_inv_id := unique rigid _ _ (Category.id_comp _)
    inv_hom_id := unique rigid _ _ (Category.id_comp _) }

def counit (x : Over (M m)) : (read rigid).obj (pull hm x) ≅ x :=
  Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (pull_value rigid x).symm)

end OrdinaryFamily

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
