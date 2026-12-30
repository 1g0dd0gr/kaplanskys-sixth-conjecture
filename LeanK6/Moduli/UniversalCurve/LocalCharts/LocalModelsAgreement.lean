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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsAssemble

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

structure Agreement (hm : 2 ≤ m) (p : A ⟶ B) (s : Option (Fin m) → (B ⟶ A))
    (x : B ⟶ M m) (f : A ⟶ C m) : Prop where
  base : ∀ {D : SchemeOver} {u : D ⟶ B} (c : Chart hm p s u), u ≫ x = c.base
  total : ∀ {D : SchemeOver} {u : D ⟶ B} (c : Chart hm p s u), c.a ≫ f = c.total

namespace Agreement

variable {x : B ⟶ M m} {f : A ⟶ C m} (e : Agreement hm p s x f)
variable (h : Covered hm p s)
include e

include h in
theorem square : p ≫ x = f ≫ Models.projection hm := by
  apply LocalModels.ext (topology.pullback_stable p (show sieve hm p s ∈ topology B from h))
  intro D a l
  let c := chosen (a ≫ p) l
  rw [← Category.assoc,e.base c]
  have w := congrArg (point a c ≫ ·) c.model.w
  rw [← Category.assoc,point_base,Category.id_comp,← e.total c,Category.assoc c.a,
    ← Category.assoc,point_source] at w
  exact w

include h in
theorem marked (i : Option (Fin m)) : s i ≫ f = x ≫ Models.marking hm i := by
  apply LocalModels.ext (show sieve hm p s ∈ topology B from h)
  intro D u l
  let c := chosen u l
  rw [← Category.assoc,← c.label,Category.assoc,e.total,c.marked,← e.base,Category.assoc]

theorem unique_lift (c : Chart hm p s u) (z : D ⟶ C m) (w : u ≫ x = z ≫ Models.projection hm) :
    ∃! a : D ⟶ A, a ≫ p = u ∧ a ≫ f = z := by
  obtain ⟨j,b,l⟩ := c.model.exists_lift (𝟙 D) z (by rw [Category.id_comp,← e.base,w])
  refine ⟨j ≫ c.a,⟨?_,?_⟩,?_⟩
  · rw [Category.assoc,← c.cart.w,← Category.assoc,b,Category.id_comp]
  · rw [Category.assoc,e.total,l]
  rintro a ⟨g,k⟩
  obtain ⟨r,t,y⟩ := c.cart.exists_lift (𝟙 D) a (by rw [Category.id_comp,g])
  have h : r = j := c.model.hom_ext (t.trans b.symm)
    (by rw [← e.total,← Category.assoc,y,k,e.total,l])
  rw [← h,y]

end Agreement

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
