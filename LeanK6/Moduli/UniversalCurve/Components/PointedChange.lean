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

public import LeanK6.Moduli.UniversalCurve.Components.PointedCategory
public import LeanK6.Moduli.UniversalCurve.Contractions.ChangeSystem
public import LeanK6.Moduli.UniversalCurve.StableFamilies.StablePresentation

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry

namespace Pointed
variable {m : ℕ} {B B' B'' : SchemeOver}

variable {X : Pointed m B} {Y : Pointed m B'} {Z : Pointed m B''}
  {f : B ⟶ B'} {g : B' ⟶ B''} (hm : 2 ≤ m)

variable (Y) (f)

def pullMark (i : Option (Fin m)) : B ⟶ Limits.pullback f Y.p :=
  pullback.lift (𝟙 B) (f ≫ Y.s i)
    (by rw [Category.assoc,Y.isSection,Category.comp_id,Category.id_comp])

theorem pullMark_base (i : Option (Fin m)) :
    Y.pullMark f i ≫ pullback.fst _ _ = 𝟙 B :=
  pullback.lift_fst _ _ _

theorem pullMark_total (i : Option (Fin m)) :
    Y.pullMark f i ≫ pullback.snd _ _ = f ≫ Y.s i :=
  pullback.lift_snd _ _ _

theorem pull_cartesian : IsPullback (pullback.snd f Y.p).left (pullback.fst f Y.p).left
    Y.p.left f.left :=
  ((IsPullback.of_hasPullback f Y.p).map (Over.forget _)).flip

def pull : Pointed m B where
  A := Limits.pullback f Y.p
  p := pullback.fst f Y.p
  s := Y.pullMark f
  isSection := Y.pullMark_base f
  flat := MorphismProperty.of_isPullback (P:=@Flat) (Y.pull_cartesian f) Y.flat
  lfp := MorphismProperty.of_isPullback (P:=@LocallyOfFinitePresentation)
    (Y.pull_cartesian f) Y.lfp
  proper := MorphismProperty.of_isPullback (P:=@IsProper) (Y.pull_cartesian f) Y.proper
  axes := Y.axes.change (IsPullback.of_hasPullback f Y.p) (Y.pullMark_total f)
  degree := Y.axes.change_degreeOne (IsPullback.of_hasPullback f Y.p)
    (Y.pullMark_total f) Y.degree

def toOriginal : Map (Y.pull f) Y f where
  hom := pullback.snd f Y.p
  over := pullback.condition.symm
  marks := Y.pullMark_total f
  compatible := Y.axes.change_compatible (IsPullback.of_hasPullback f Y.p) (Y.pullMark_total f)

theorem pull_base : (Y.pull f).base hm = f ≫ Y.base hm :=
  Map.base_eq hm (Y.toOriginal f)

def universal (hm : 2 ≤ m) : Pointed m (M m) where
  A := C m
  p := Models.projection hm
  s := Models.marking hm
  isSection := (Models.universal_stable hm).sections
  flat := (Models.universal_stable hm).flat
  lfp := (Models.universal_stable hm).presentation
  proper := (Models.universal_stable hm).proper
  axes := Contraction.FromData.system hm
  degree := Classification.universal_degreeOne hm

theorem universal_base : (universal hm).base hm = 𝟙 (M m) := by
  apply over_test
  intro S t
  apply (classify hm S).injective
  rw [base,Comparison.base_test,Category.comp_id]
  exact Contraction.FromData.base_eq hm t

def family (x : B ⟶ M m) : Pointed m B := (universal hm).pull x

theorem family_base (x : B ⟶ M m) : (family hm x).base hm = x := by
  rw [family,pull_base,universal_base,Category.comp_id]

end Pointed

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
