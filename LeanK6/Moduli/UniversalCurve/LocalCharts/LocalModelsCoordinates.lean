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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsCompare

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

def chosen (u : D ⟶ B) (h : sieve hm p s u) : Chart hm p s u :=
  Classical.choice h

def point (a : D ⟶ A) (c : Chart hm p s (a ≫ p)) : D ⟶ c.Y :=
  c.cart.lift (𝟙 D) a (Category.id_comp _)

theorem point_base (a : D ⟶ A) (c : Chart hm p s (a ≫ p)) : point a c ≫ c.q = 𝟙 D :=
  c.cart.lift_fst _ _ _

theorem point_source (a : D ⟶ A) (c : Chart hm p s (a ≫ p)) : point a c ≫ c.a = a :=
  c.cart.lift_snd _ _ _

variable (rigid : ProjectionUnique hm)
include rigid

theorem point_total (c : Chart hm p s u) (a : E ⟶ A) (d : Chart hm p s (a ≫ p))
    (f : E ⟶ c.Y) (h : f ≫ c.a = a) :
    f ≫ c.total = point a d ≫ d.total := by
  apply c.read_at d (f ≫ c.q) rigid
  · rw [point_source,h]
  · rw [← Category.assoc,point_base,Category.id_comp]
  · rw [Category.assoc,c.cart.w,← Category.assoc,h]

theorem point_natural (a : D ⟶ A) (c : Chart hm p s (a ≫ p))
    (b : E ⟶ D) (d : Chart hm p s ((b ≫ a) ≫ p)) :
    b ≫ point a c ≫ c.total = point (b ≫ a) d ≫ d.total := by
  rw [← Category.assoc]
  exact point_total rigid c (b ≫ a) d _ (by rw [Category.assoc,point_source])

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
