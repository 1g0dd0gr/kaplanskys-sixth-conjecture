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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.TransportLines
public import LeanK6.Moduli.UniversalCurve.StableFamilies.Projected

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

namespace Comparison

variable {m : ℕ} {p : A ⟶ B} (R : Comparison m p) (hm : 2 ≤ m)

open Windows

variable {T : Tree m} (q : Slot T)

abbrev patch :=
  Limits.pullback (R.classifier hm) (Window.onto hm q ≫ Models.projection hm)

abbrev foot : R.patch hm q ⟶ B := pullback.fst _ _
abbrev top : R.patch hm q ⟶ space (Window.patch hm q) := pullback.snd _ _

theorem patch_square :
    R.foot hm q ≫ R.classifier hm =
      R.top hm q ≫ Window.onto hm q ≫ Models.projection hm :=
  pullback.condition

def model : R.patch hm q ⟶ Pull.curve hm (R.classifier hm) :=
  pullback.lift (R.foot hm q) (R.top hm q ≫ Window.onto hm q)
    (by rw [R.patch_square,Category.assoc])

theorem model_base : R.model hm q ≫ Pull.π hm (R.classifier hm) = R.foot hm q :=
  pullback.lift_fst _ _ _

theorem model_total :
    R.model hm q ≫ Pull.total hm (R.classifier hm) = R.top hm q ≫ Window.onto hm q :=
  pullback.lift_snd _ _ _

theorem cartesian :
    IsPullback (R.top hm q) (R.model hm q)
      (Window.onto hm q) (Pull.total hm (R.classifier hm)) := by
  refine IsPullback.of_bot ?_ (R.model_total hm q).symm
    (IsPullback.of_hasPullback (R.classifier hm) (Models.projection hm)).flip
  rw [R.model_base]
  exact (IsPullback.of_hasPullback _ _).flip

instance model_open : IsOpenImmersion (R.model hm q).left :=
  MorphismProperty.of_isPullback (P:=@IsOpenImmersion)
    ((R.cartesian hm q).map (Over.forget _)) (Window.onto_open hm q)

variable [Flat p.left] [LocallyOfFinitePresentation p.left] [IsProper p.left]
variable (h : R.Recognized)

def into : R.patch hm q ⟶ A := R.model hm q ≫ (R.iso hm h).inv

theorem into_base : R.into hm q h ≫ p = R.foot hm q := by
  have e : (R.iso hm h).inv ≫ p = Pull.π hm (R.classifier hm) :=
    ((R.iso hm h).inv_comp_eq).mpr (R.iso_base hm h).symm
  rw [into,Category.assoc,e,model_base]

theorem into_universal :
    R.into hm q h ≫ R.universal hm = R.top hm q ≫ Window.onto hm q := by
  have l : (R.iso hm h).hom ≫ Pull.total hm (R.classifier hm) = R.universal hm :=
    R.total hm
  rw [into,← l,Category.assoc,Iso.inv_hom_id_assoc,model_total]

instance into_open : IsOpenImmersion (R.into hm q h).left := by
  change IsOpenImmersion ((R.model hm q).left ≫ ((Over.forget _).mapIso (R.iso hm h)).inv)
  infer_instance

end Comparison

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
