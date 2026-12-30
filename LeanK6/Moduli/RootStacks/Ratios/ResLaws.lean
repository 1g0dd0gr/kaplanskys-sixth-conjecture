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

public import LeanK6.Moduli.RootStacks.Ratios.ClassifyRes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 36000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Line
variable [Fact (2 ≤ m)] [NeZero r]

def restrictOne (x : Discrete (CrossRatios m S)) :
    (restrictRatios m (𝟙 S)).obj x ≅ x :=
  eqToIso (congrArg Discrete.mk (pull_id x.as))

def restrictComp (x : Discrete (CrossRatios m S)) (f : T ⟶ S) (g : U ⟶ T) :
    (restrictRatios m g).obj ((restrictRatios m f).obj x) ≅
      (restrictRatios m (g ≫ f)).obj x :=
  eqToIso (congrArg Discrete.mk (pull_comp f g x.as))

theorem presentationAt_map {x y : Discrete (CrossRatios m S)} (p : x ⟶ y) :
    (canonical m S).map p ≫ (presentationAt y).hom =
      (presentationAt x).hom ≫ (bundle m 1 S).map ((lift m S).map p) :=
by
  have e : x = y := Discrete.ext (Discrete.eq_of_hom p)
  subst y
  rw [show p = 𝟙 x from Subsingleton.elim _ _, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]

theorem compare_id (x : Discrete (CrossRatios m S)) :
    (canonical m S).map (restrictOne x).hom = (comparisonRes x (𝟙 S)).hom := by
  apply (cancel_mono (presentationAt x).hom).mp
  rw [presentationAt_map]
  have e : (lift m S).map (restrictOne x).hom = representative x (𝟙 S) := Ordinary.thin _ _
  rw [e]
  have e := compare_square x (𝟙 S)
  unfold presentationRes at e
  rw [restrictIso_id] at e
  exact e.symm

theorem lift_comp (x : Discrete (CrossRatios m S)) (f : T ⟶ S) (g : U ⟶ T) :
    (bundle m 1 U).map ((lift m U).map (restrictComp x f g).hom) ≫ (liftRes x (g ≫ f)).hom =
      (liftRes ((restrictRatios m f).obj x) g).hom ≫ (liftRes x f).hom.restrict g := by
  let a := (lift m U).map (restrictComp x f g).hom
  let b := representative x (g ≫ f)
  let c := representative ((restrictRatios m f).obj x) g
  let d := (representative x f).restrict g
  have e : a ≫ b = c ≫ d := Ordinary.thin _ _
  exact ((bundle m 1 U).map_comp a b).symm.trans ((congrArg ((bundle m 1 U).map) e).trans
    ((bundle m 1 U).map_comp c d))

theorem compare_twice (x : Discrete (CrossRatios m S)) (f : T ⟶ S) (g : U ⟶ T) :
    (comparisonRes x f).hom.restrict g ≫ (presentationRes x (g ≫ f)).hom =
      (presentationRes ((restrictRatios m f).obj x) g).hom ≫ (liftRes x f).hom.restrict g := by
  let G := Section.pull (atlas m) g
  unfold presentationRes
  rw [restrictIso_comp,restrictIso_hom (presentationAt ((restrictRatios m f).obj x))]
  exact (G.map_comp (comparisonRes x f).hom (presentationRes x f).hom).symm.trans
    ((congrArg G.map (compare_square x f)).trans (G.map_comp _ _))

theorem compare_comp (x : Discrete (CrossRatios m S)) (f : T ⟶ S) (g : U ⟶ T) :
    (canonical m U).map (restrictComp x f g).hom ≫ (comparisonRes x (g ≫ f)).hom =
      (comparisonRes ((restrictRatios m f).obj x) g).hom ≫ (comparisonRes x f).hom.restrict g := by
  apply (cancel_mono (presentationRes x (g ≫ f)).hom).mp
  rw [Category.assoc,Category.assoc,compare_square,compare_twice,
    ← Category.assoc,presentationAt_map,Category.assoc,lift_comp,
    ← Category.assoc,← Category.assoc,compare_square]

def resId (Z : Roots m r S) : restrictData Z (𝟙 S) ≅ Z := by
  refine Comma.isoMk (restrictOne Z.left) (Iso.refl _) ?_
  rw [Iso.refl_hom,CategoryTheory.Functor.map_id,Category.comp_id,compare_id]
  rfl

def resComp (Z : Roots m r S) (f : T ⟶ S) (g : U ⟶ T) :
    restrictData (restrictData Z f) g ≅ restrictData Z (g ≫ f) := by
  refine Comma.isoMk (restrictComp Z.left f g) (Iso.refl _) ?_
  rw [Iso.refl_hom,CategoryTheory.Functor.map_id,Category.comp_id]
  dsimp only [restrictData]
  rw [← Category.assoc,compare_comp,Category.assoc]
  let a := (comparisonRes ((restrictRatios m f).obj Z.left) g).hom
  let b := (comparisonRes Z.left f).hom
  exact congrArg (a ≫ ·) ((Section.pull (atlas m) g).map_comp b (Z.hom.restrict f)).symm

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
