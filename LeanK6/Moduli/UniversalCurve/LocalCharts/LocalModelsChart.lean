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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsTopology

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

structure Chart (hm : 2 ≤ m) (p : A ⟶ B) (s : Option (Fin m) → (B ⟶ A)) (u : D ⟶ B) where
  Y : SchemeOver
  q : Y ⟶ D
  a : Y ⟶ A
  cart : IsPullback q a u p
  mark : Option (Fin m) → (D ⟶ Y)
  sec : ∀ i, mark i ≫ q = 𝟙 D
  label : ∀ i, mark i ≫ a = u ≫ s i
  base : D ⟶ M m
  total : Y ⟶ C m
  model : IsPullback q total base (Models.projection hm)
  marked : ∀ i, mark i ≫ total = base ≫ Models.marking hm i

def Chart.restrict (c : Chart hm p s u) (r : E ⟶ D) : Chart hm p s (r ≫ u) where
  Y := Limits.pullback r c.q
  q := pullback.fst _ _
  a := pullback.snd _ _ ≫ c.a
  cart := (IsPullback.of_hasPullback r c.q).paste_vert c.cart
  mark i := pullback.lift (𝟙 E) (r ≫ c.mark i)
    (by rw [Category.id_comp,Category.assoc,c.sec,Category.comp_id])
  sec _ := pullback.lift_fst _ _ _
  label _ := by rw [← Category.assoc,pullback.lift_snd,Category.assoc,c.label,Category.assoc]
  base := r ≫ c.base
  total := pullback.snd _ _ ≫ c.total
  model := (IsPullback.of_hasPullback r c.q).paste_vert c.model
  marked _ := by rw [← Category.assoc,pullback.lift_snd,Category.assoc,c.marked,Category.assoc]

def sieve (hm : 2 ≤ m) (p : A ⟶ B) (s : Option (Fin m) → (B ⟶ A)) : Sieve B where
  arrows := fun {_} u => Nonempty (Chart hm p s u)
  downward_closed := fun h r => h.map (·.restrict r)

def Covered (hm : 2 ≤ m) (p : A ⟶ B) (s : Option (Fin m) → (B ⟶ A)) : Prop :=
  sieve hm p s ∈ topology B

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
