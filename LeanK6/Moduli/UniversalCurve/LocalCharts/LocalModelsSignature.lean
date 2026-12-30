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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsAtlas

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

theorem Covered.of_cartesian (hm : 2 ≤ m) (sec : ∀ i, s i ≫ p = 𝟙 B)
    (x : B ⟶ M m) (f : A ⟶ C m) (u : IsPullback p f x (Models.projection hm))
    (k : ∀ i, s i ≫ f = x ≫ Models.marking hm i) : Covered hm p s := by
  let c : Chart hm p s (𝟙 B) := {
    Y := A, q := p, a := 𝟙 A, cart := IsPullback.of_vert_isIso ⟨by simp⟩
    mark := s, sec := sec, label := fun i => by simp
    base := x, total := f, model := u, marked := k }
  apply topology.superset_covering _ (topology.top_mem _)
  intro D v _
  exact (Category.comp_id v) ▸ (show sieve hm p s (v ≫ 𝟙 B) from ⟨c.restrict v⟩)

structure OrdinaryFamily (hm : 2 ≤ m) where
  base : SchemeOver
  space : SchemeOver
  projection : space ⟶ base
  markings : Option (Fin m) → (base ⟶ space)
  covered : Covered hm projection markings

namespace OrdinaryFamily

structure Map (U V : OrdinaryFamily hm) where
  base : U.base ⟶ V.base
  total : U.space ⟶ V.space
  cartesian : IsPullback U.projection total base V.projection
  marked : ∀ i, U.markings i ≫ total = base ≫ V.markings i

namespace Map

variable {U V W : OrdinaryFamily hm}

@[ext] theorem ext {g h : Map U V} (b : g.base = h.base) (e : g.total = h.total) : g = h := by
  cases g
  cases h
  simp_all only

def id (U : OrdinaryFamily hm) : Map U U where
  base := 𝟙 _
  total := 𝟙 _
  cartesian := IsPullback.of_vert_isIso ⟨by simp⟩
  marked i := by simp

def compose (g : Map U V) (h : Map V W) : Map U W where
  base := g.base ≫ h.base
  total := g.total ≫ h.total
  cartesian := g.cartesian.paste_vert h.cartesian
  marked i := by rw [← Category.assoc,g.marked,Category.assoc,h.marked,Category.assoc]

end Map

instance : Category (OrdinaryFamily hm) where
  Hom := Map
  id := Map.id
  comp := Map.compose
  id_comp := fun _ => Map.ext (Category.id_comp _) (Category.id_comp _)
  comp_id := fun _ => Map.ext (Category.comp_id _) (Category.comp_id _)
  assoc := fun _ _ _ => Map.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

end OrdinaryFamily

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
