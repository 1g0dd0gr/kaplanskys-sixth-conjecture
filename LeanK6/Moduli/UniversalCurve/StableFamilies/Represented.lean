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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.AffineMaps

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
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

abbrev points (A : SchemeOver) : Siteᵒᵖ ⥤ Type 1 := homs A ⋙ uliftFunctor

theorem points_sheaf (A : SchemeOver) : Presieve.IsSheaf etaleTopology (points A) :=
  (Presieve.isSheaf_comp_uliftFunctor_iff _).mpr (homs_sheaf A)

namespace Atlas

variable (P : Atlas (points A)) (c : P.Covers)

def readScheme : P.scheme ⟶ A :=
  P.byPoints (fun {Y} u => (P.represent (points_sheaf A) c Y u).down)
    (by
      intro X Y u f
      rw [P.represent_natural]
      rfl)

theorem read_scheme (u : space X ⟶ P.scheme) :
    u ≫ P.readScheme c = (P.represent (points_sheaf A) c X u).down := by
  rw [readScheme,byPoints_apply]
  intro X Y u f
  rw [P.represent_natural]
  rfl

instance iso_read : IsIso (P.readScheme c) := by
  apply iso_of_affine
  intro X
  refine ⟨?_,?_⟩
  · intro u v e
    dsimp only at e
    rw [P.read_scheme,P.read_scheme] at e
    exact (P.represent (points_sheaf A) c X).injective (ULift.ext e)
  · intro u
    exact ⟨(P.represent (points_sheaf A) c X).symm (ULift.up u),by dsimp only;rw [P.read_scheme,Equiv.apply_symm_apply]⟩

def includeChart (i : P.I) : space (P.U i) ⟶ A :=
  P.into i ≫ P.readScheme c

theorem include_apply (i : P.I) (f : X ⟶ P.U i) :
    send f ≫ P.includeChart c i = (P.point i f).down := by
  rw [includeChart,← Category.assoc,P.read_scheme,P.represent_chart]

instance include_open (i : P.I) : IsOpenImmersion (P.includeChart c i).left := by
  change IsOpenImmersion ((P.into i).left ≫ (Over.forget _).map (P.readScheme c))
  infer_instance

theorem cover (x : A.left) : ∃ (i : P.I) (y : (space (P.U i)).left),
    (P.includeChart c i).left y = x := by
  let e := (Over.forget _).mapIso (asIso (P.readScheme c))
  obtain ⟨i,y,h⟩ := P.jointly (e.inv x)
  refine ⟨i,y,?_⟩
  change e.hom ((P.into i).left y) = x
  rw [h]
  exact congrArg (fun f : A.left ⟶ A.left => f x) e.inv_hom_id

end Atlas

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
