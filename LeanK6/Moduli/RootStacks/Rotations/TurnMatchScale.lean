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

public import LeanK6.Moduli.RootStacks.Rotations.TurnRegularMatch

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17500
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement


open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed
open scoped Pseudofunctor.StrongTrans

variable {S T U V : Site} {r : ℕ} [NeZero r]
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩

open RootComparison RootComparison.Etale.Bundled SiteCover
open scoped CategoryTheory.Prod

variable {K : Type} [CommRing K] [Algebra ℂ K]
def coefficient3 {x : (domain3 r).C} {z : (Bundle.objects 3 r).C} (p : Matching x z)
    (k : Index 3) : ℂ :=
  (multiplier (S:=complexPoint)
      (X:=Affine.left x) (Y:=Affine.right x) (Z:=z) p k (𝟙 complexPoint)
      (etale_le_pointTopology _ (overlap_cover (S:=complexPoint)
        (X:=Affine.left x) (Y:=Affine.right x) (Z:=z)) _)).val

theorem evaluative (F : Rule (roots 3 r) (roots 3 r) 3 r)
    (u : Section (roots 3 r) complexPoint × Section (roots 3 r) complexPoint)
    (z : Section (roots 3 r) complexPoint) (p : z ⟶ F.outputPoints.obj u)
    (k : Index 3) (h : z.domain (𝟙 complexPoint)) (d : F.domain u.1 u.2 (𝟙 complexPoint)) :
    ((evaluateCurve 3 r).map p).scale k * (F.compare.hom.app u).scale k =
      (Framed.scale (F.frameArrow (X:=u.1) (Y:=u.2) (Z:=z) p (𝟙 _) h d) k).val := rfl

theorem matching_scale {x : (domain3 r).C} {z : (Bundle.objects 3 r).C} (p : Matching x z)
    (k : Index 3) : (matchArrow p).scale k = coefficient3 p k :=
  let u := axisPoints x
  let v := (atlasFamily 3 r).obj z
  let h := etale_le_pointTopology _ (overlap_cover (S:=complexPoint)
    (X:=Affine.left x) (Y:=Affine.right x) (Z:=z)) (𝟙 complexPoint)
  ((comparisonData r).property u _ ((evaluateCurve 3 r).map p) k).trans (evaluative (rule r) u v p k h.1 h.2)

theorem scale_polynomial {x : (domain3 r).Pt K} {z : (Bundle.objects 3 r).Pt K}
    (p : Matching x z) (k : Index 3) :
    ∃ b : K, ∀ φ : K →ₐ[ℂ] ℂ, φ b = (matchArrow (restrictArrow p φ)).scale k := by
  let S := op (CommAlgCat.of ℂ K)
  obtain ⟨b,hb⟩ := multiplier_descends (X:=Affine.left x) (Y:=Affine.right x) (Z:=z) (S:=S) p k
  refine ⟨b.val,fun φ => ?_⟩
  let f : complexPoint ⟶ S := (CommAlgCat.ofHom φ).op
  have h := etale_le_pointTopology _ (overlap_cover (S:=S)
    (X:=Affine.left x) (Y:=Affine.right x) (Z:=z)) f
  exact (congrArg Units.val (hb f h)).trans (matching_scale (restrictArrow p φ) k).symm

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
