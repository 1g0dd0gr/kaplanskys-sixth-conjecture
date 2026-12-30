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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Glue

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


open AlgebraicGeometry

local notation "C₀" => CommRingCat.of ℂ
local notation "B₀" => Spec C₀
local notation "Ψ" => algSpec C₀
local notation "Φ" => (Ψ) ⋙ Over.forget B₀


local instance : PreservesLimitsOfShape WalkingCospan (Ψ) :=
  (preservesLimitsOfSize_algSpec.{0,0} (R:=C₀)).preservesLimitsOfShape


local instance : (Ψ).Full := algSpec.instFull (R:=C₀)
local instance : (Ψ).Faithful := algSpec.instFaithful (R:=C₀)

abbrev SchemeOver := Over (B₀)

abbrev space (X : Site) := (Ψ).obj X

abbrev send (f : X ⟶ Y) := (Ψ).map f

theorem send_comp (f : X ⟶ Y) (g : Y ⟶ Z) : send (f ≫ g) = send f ≫ send g :=
  (Ψ).map_comp f g

theorem send_injective : Function.Injective (send (X:=X) (Y:=Y)) :=
  (Ψ).map_injective

theorem over_ext {A B : SchemeOver} {f g : A ⟶ B} (e : f.left = g.left) : f = g :=
  (Over.forget _).map_injective e

namespace Atlas
variable (P : Atlas F) (i j : P.I)

def gluedData : Scheme.GlueData where
  toGlueData := P.glue.mapGlueData (Φ)
  f_open i j := IsOpenImmersion.of_isLocalization
    (R:=(P.U i).unop) (S:=Localization.Away (P.key i j)) (P.key i j)

def toBase : P.gluedData.glued ⟶ B₀ :=
  Multicoequalizer.desc P.gluedData.diagram _ (fun i => (space (P.U i)).hom) (by
    rintro ⟨i,j⟩
    change (send (P.left i j)).left ≫ (space (P.U i)).hom =
      ((send (P.swap i j)).left ≫ (send (P.left j i)).left) ≫ (space (P.U j)).hom
    rw [Category.assoc,Over.w,Over.w,Over.w])

theorem into_base : P.gluedData.ι i ≫ P.toBase = (space (P.U i)).hom :=
  Multicoequalizer.π_desc P.gluedData.diagram _ _ _ i

def scheme : SchemeOver := Over.mk P.toBase

def into : space (P.U i) ⟶ P.scheme :=
  Over.homMk (P.gluedData.ι i) (P.into_base i)

instance into_open : IsOpenImmersion (P.into i).left :=
  P.gluedData.ι_isOpenImmersion i

theorem jointly (x : P.scheme.left) : ∃ (i : P.I) (y : (space (P.U i)).left),
    (P.into i).left y = x :=
  P.gluedData.ι_jointly_surjective x

theorem glue_condition :
    send (P.left i j) ≫ P.into i = send (P.right i j) ≫ P.into j := by
  apply over_ext
  rw [← P.swap_left,send_comp]
  change _ = (_ ≫ _) ≫ _
  rw [Category.assoc]
  exact (P.gluedData.glue_condition i j).symm

theorem pullback :
    IsPullback (send (P.left i j)).left (send (P.right i j)).left
      (P.into i).left (P.into j).left := by
  rw [← P.swap_left,send_comp]
  exact IsPullback.of_isLimit (P.gluedData.vPullbackConeIsLimit i j)

end Atlas

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
