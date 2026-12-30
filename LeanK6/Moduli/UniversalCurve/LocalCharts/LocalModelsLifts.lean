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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsAgreement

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

namespace Agreement

variable {x : B ⟶ M m} {f : A ⟶ C m} (e : Agreement hm p s x f)
variable (u : D ⟶ B) (z : D ⟶ C m) (w : u ≫ x = z ≫ Models.projection hm)
include e w

theorem local_lift (g : E ⟶ D) (l : (sieve hm p s).pullback u g) :
    ∃! a : E ⟶ A, a ≫ p = g ≫ u ∧ a ≫ f = g ≫ z :=
  e.unique_lift (chosen (g ≫ u) l) (g ≫ z) (by rw [Category.assoc,w,Category.assoc])

def value (g : E ⟶ D) (l : (sieve hm p s).pullback u g) : E ⟶ A :=
  (e.local_lift u z w g l).choose

theorem property (g : E ⟶ D) (l : (sieve hm p s).pullback u g) :
    e.value u z w g l ≫ p = g ≫ u ∧ e.value u z w g l ≫ f = g ≫ z :=
  (e.local_lift u z w g l).choose_spec.1

theorem global_lift (h : Covered hm p s) :
    ∃! a : D ⟶ A, a ≫ p = u ∧ a ≫ f = z := by
  have c := topology.pullback_stable u (show sieve hm p s ∈ topology _ from h)
  have n {E F : SchemeOver} (g : E ⟶ D) (l : (sieve hm p s).pullback u g) (j : F ⟶ E) :
      j ≫ e.value u z w g l =
        e.value u z w (j ≫ g) (((sieve hm p s).pullback u).downward_closed l j) := by
    apply (e.local_lift u z w (j ≫ g) (((sieve hm p s).pullback u).downward_closed l j)).choose_spec.2
    rw [Category.assoc,Category.assoc _ _ f,(e.property u z w g l).1,(e.property u z w g l).2,
      Category.assoc,Category.assoc]
    exact ⟨rfl,rfl⟩
  obtain ⟨a,t⟩ := LocalModels.glue c (fun g l => e.value u z w g l) n
  refine ⟨a,⟨?_,?_⟩,?_⟩
  · apply LocalModels.ext c
    intro E g l
    rw [← Category.assoc,t g l,(e.property u z w g l).1]
  · apply LocalModels.ext c
    intro E g l
    rw [← Category.assoc,t g l,(e.property u z w g l).2]
  · rintro b ⟨i,j⟩
    apply LocalModels.ext c
    intro E g l
    rw [t g l]
    apply (e.local_lift u z w g l).choose_spec.2
    rw [Category.assoc,Category.assoc _ _ f,i,j]
    exact ⟨rfl,rfl⟩

end Agreement

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
