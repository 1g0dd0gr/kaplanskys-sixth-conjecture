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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.ModelWindow
public import LeanK6.Moduli.UniversalCurve.LocalCharts.RelativeReduced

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

open Windows

variable {m : ℕ} (hm : 2 ≤ m) {p : A ⟶ B} (x : B ⟶ M m) (f : A ⟶ C m)
variable (u : IsPullback p f x (Models.projection hm)) [AlgebraicGeometry.IsReduced B.left]

include u in
theorem reduced_neighborhood (a : A.left) :
    ∃ (Z : Scheme.{0}) (g : Z ⟶ A.left), IsOpenImmersion g ∧
      a ∈ Set.range g ∧ AlgebraicGeometry.IsReduced Z := by
  obtain ⟨X,t,d,T,h,q,j,i,_,_,o,r⟩ := model_window hm x f u a
  have : _root_.IsReduced X.unop := (affine_isReduced_iff (CommRingCat.of X.unop)).mp
    (isReduced_of_isOpenImmersion t.left)
  refine ⟨_,(RelativeChart.ι hm h q).left ≫ j.left,inferInstance,r,?_⟩
  exact (affine_isReduced_iff (CommRingCat.of (Coordinate hm h q))).mpr (reduced_chart hm h q)

include u in
theorem reduced_total : AlgebraicGeometry.IsReduced A.left := by
  choose Z g o r d using reduced_neighborhood hm x f u
  let c : A.left.OpenCover := {
    I₀ := A.left, X := Z, f := g
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun a => ⟨a,r a⟩,o⟩ }
  exact (AlgebraicGeometry.IsReduced.iff_of_openCover _ c).mpr d

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
