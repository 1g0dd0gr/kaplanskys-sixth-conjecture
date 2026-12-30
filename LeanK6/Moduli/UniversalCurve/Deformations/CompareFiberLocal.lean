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

public import LeanK6.Moduli.UniversalCurve.Deformations.CompareFiberSpec

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 175000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootRatios.CompareFiber
open scoped Classical
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {S T U X Y Z : Scheme.{u}}

theorem iso_affine_base {R : CommRingCat.{u}} (q : Y ⟶ Spec R) (f : X ⟶ Y)
    [IsFinite f] [Flat (f ≫ q)] [LocallyOfFinitePresentation q]
    [LocallyOfFinitePresentation (f ≫ q)] (h : Fields q f) : IsIso f := by
  refine IsZariskiLocalAtTarget.of_openCover (P:=MorphismProperty.isomorphisms Scheme)
    (f:=f) Y.affineCover fun i => ?_
  let g := Y.affineCover.f i
  let v := pullback.snd f g
  have e : v ≫ g ≫ q = pullback.fst f g ≫ f ≫ q := by
    rw [← Category.assoc,← pullback.condition,Category.assoc]
  have : Flat (v ≫ g ≫ q) := by rw [e]; infer_instance
  have : LocallyOfFinitePresentation (v ≫ g ≫ q) := by rw [e]; infer_instance
  exact iso_affine_target (g ≫ q) v (h.target (𝟙 _) g _ (Category.comp_id _))

theorem iso_of_finite (q : Y ⟶ S) (f : X ⟶ Y)
    [IsFinite f] [hp : Flat (f ≫ q)] [LocallyOfFinitePresentation q]
    [hd : LocallyOfFinitePresentation (f ≫ q)] (h : Fields q f) : IsIso f := by
  refine IsZariskiLocalAtTarget.of_openCover (P:=MorphismProperty.isomorphisms Scheme)
    (f:=f) (S.affineCover.pullback₁ q) fun i => ?_
  let a := S.affineCover.f i
  let g := pullback.fst q a
  let b := pullback.snd q a
  let v := pullback.snd f g
  have w : IsPullback (pullback.fst f g) (v ≫ b) (f ≫ q) a :=
    (IsPullback.of_hasPullback f g).paste_vert (IsPullback.of_hasPullback q a)
  have : Flat (v ≫ b) := MorphismProperty.of_isPullback w hp
  have : LocallyOfFinitePresentation (v ≫ b) := MorphismProperty.of_isPullback w hd
  exact iso_affine_base b v (h.target a g b pullback.condition.symm)

end LeanK6.Divisibility.RootRatios.CompareFiber
end
