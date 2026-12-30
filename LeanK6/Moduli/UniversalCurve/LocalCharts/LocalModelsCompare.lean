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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.LocalModelsChart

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

namespace Chart

variable (c : Chart hm p s u) (d : Chart hm p s v) (r : E ⟶ D) (w : r ≫ u = v)

def transfer : d.Y ⟶ c.Y :=
  c.cart.lift (d.q ≫ r) d.a (by rw [Category.assoc,w,d.cart.w])

theorem transfer_base : c.transfer d r w ≫ c.q = d.q ≫ r :=
  c.cart.lift_fst _ _ _

theorem transfer_source : c.transfer d r w ≫ c.a = d.a :=
  c.cart.lift_snd _ _ _

theorem transfer_cart : IsPullback d.q (c.transfer d r w) r c.q := by
  apply IsPullback.of_bot _ (c.transfer_base d r w).symm c.cart
  rw [w,c.transfer_source]
  exact d.cart

theorem transfer_mark (i : Option (Fin m)) : d.mark i ≫ c.transfer d r w = r ≫ c.mark i := by
  apply c.cart.hom_ext
  · rw [Category.assoc,c.transfer_base,← Category.assoc,d.sec,Category.id_comp,Category.assoc,
      c.sec,Category.comp_id]
  · rw [Category.assoc,c.transfer_source,d.label,Category.assoc,c.label,← Category.assoc,w]

variable (rigid : ProjectionUnique hm)
include rigid

theorem compare : d.base = r ≫ c.base ∧ d.total = c.transfer d r w ≫ c.total :=
  ProjectionUnique.cartesian_eq hm rigid d.sec d.base d.total d.model d.marked c.base c.total
    c.model c.marked r _ (c.transfer_cart d r w) (c.transfer_mark d r w)

theorem read_at (f : F ⟶ c.Y) (g : F ⟶ d.Y) (e : f ≫ c.a = g ≫ d.a)
    (l : f ≫ c.q = g ≫ d.q ≫ r) (w : r ≫ u = v) : f ≫ c.total = g ≫ d.total := by
  have k : f = g ≫ c.transfer d r w :=
    c.cart.hom_ext (by rw [Category.assoc,c.transfer_base,l])
      (by rw [Category.assoc,c.transfer_source,e])
  rw [k,Category.assoc,(c.compare d r w rigid).2]

end Chart

end LocalModels

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
