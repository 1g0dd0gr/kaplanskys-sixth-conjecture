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

public import LeanK6.Moduli.UniversalCurve.Components.ProjectionDescent
public import LeanK6.Moduli.UniversalCurve.Components.ProjectionMarks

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

namespace ProjectionUnique

open FamilyOf
variable {m : ℕ} (hm : 2 ≤ m) (rigid : ProjectionUnique hm)
include rigid

variable (d d' : Data m X.unop) (a : curve hm d ⟶ curve hm d')
variable (b : a ≫ π hm d' = π hm d) (s : ∀ i, mark hm d i ≫ a = mark hm d' i)
variable (c : ∀ (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (t : space (spec K) ⟶ curve hm d), t ≫ a ≫ total hm d' = t ≫ total hm d)
include b s c

theorem compare_project (D : Distance m) :
    a ≫ projectTo hm d' D.ne = projectTo hm d D.ne := by
  apply rigid X d D
  · rw [Category.assoc,project_base,b]
  · intro i h
    rw [← Category.assoc,s]
    exact project_triple hm d' d D i h
  · intro K _ _ _ t
    rw [← Category.assoc]
    exact project_of_total hm d' d (t ≫ a) t (by rw [Category.assoc,b])
      (by rw [Category.assoc,c]) D

theorem compare_data : d.Rel d' := by
  apply rel_of_project hm d d'
  intro D i
  rw [← compare_project hm rigid d d' a b s c D,← Category.assoc,s]

theorem compare_total : a ≫ total hm d' = total hm d := by
  apply over_test
  intro Y u
  rw [← Category.assoc]
  exact total_of_project hm d' d (u ≫ a) u (by rw [Category.assoc,b])
    (compare_data hm rigid d d' a b s c).symm
    (fun D => by rw [Category.assoc,compare_project hm rigid d d' a b s c D])

end ProjectionUnique

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
