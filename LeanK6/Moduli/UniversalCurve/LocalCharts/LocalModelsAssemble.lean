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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsCoordinates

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

variable (rigid : ProjectionUnique hm) (h : Covered hm p s)
include rigid h

theorem global_base :
    ∃ x : B ⟶ M m, ∀ {D : SchemeOver} {u : D ⟶ B} (c : Chart hm p s u), u ≫ x = c.base := by
  have l : ∀ {D E : SchemeOver} (u : D ⟶ B) (a : sieve hm p s u) (v : E ⟶ D),
      v ≫ (chosen u a).base = (chosen (v ≫ u) ((sieve hm p s).downward_closed a v)).base :=
    fun u a v => ((chosen u a).compare _ v rfl rigid).1.symm
  obtain ⟨x,e⟩ := LocalModels.glue (P:=sieve hm p s) h (fun u a => (chosen u a).base) l
  refine ⟨x,?_⟩
  intro D u c
  have a : sieve hm p s u := ⟨c⟩
  rw [e u a,((chosen u a).compare c (𝟙 D) (Category.id_comp u) rigid).1,Category.id_comp]

def value (a : D ⟶ A) (l : (sieve hm p s).pullback p a) : D ⟶ C m :=
  point a (chosen (a ≫ p) l) ≫ (chosen (a ≫ p) l).total

theorem global_total :
    ∃ f : A ⟶ C m, ∀ {D : SchemeOver} {u : D ⟶ B} (c : Chart hm p s u), c.a ≫ f = c.total := by
  have q := topology.pullback_stable p (show sieve hm p s ∈ topology B from h)
  obtain ⟨f,e⟩ := LocalModels.glue q (fun a l => value a l)
    (fun a l b => point_natural rigid a (chosen _ l) b (chosen _ _))
  refine ⟨f,?_⟩
  intro D u c
  have l : (sieve hm p s).pullback p c.a := by
    change Nonempty (Chart hm p s (c.a ≫ p))
    rw [← c.cart.w]
    exact ⟨c.restrict c.q⟩
  rw [e c.a l]
  exact (point_total rigid c c.a (chosen _ l) (𝟙 _) (Category.id_comp _)).symm.trans (Category.id_comp _)

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
