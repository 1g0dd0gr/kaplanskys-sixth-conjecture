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

public import LeanK6.Moduli.UniversalCurve.LocalCharts.WindowAtlas
public import LeanK6.Moduli.UniversalCurve.Components.TreeScheme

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


open Universal Windows Data.Moving

namespace Window

variable {m : ℕ} {T U : Tree m} (hm : 2 ≤ m) (q : Slot T) (r : Slot U)

open AlgebraicGeometry

def identify : (atlas hm).scheme ≅ C m :=
  (atlas hm).changeOfAtlas (coarse _) (descent _) (covers hm) (coarse_cover (Models.next hm))

def onto : space (patch hm q) ⟶ C m :=
  (atlas hm).into ⟨T,q⟩ ≫ (identify hm).hom

theorem classify_onto (f : X ⟶ patch hm q) :
    classify (Models.next hm) X (send f ≫ onto hm q) = value hm q f :=
  (atlas hm).classify_piece (coarse _) (descent _) (covers hm)
    (coarse_cover (Models.next hm)) ⟨T,q⟩ f

theorem square :
    onto hm q ≫ Models.projection hm = send (foot hm q) ≫ baseChart T := by
  apply (classify hm _).injective
  rw [Models.forget,classify_baseChart]
  have e := classify_onto hm q (𝟙 (patch hm q))
  rw [show send (𝟙 (patch hm q)) = 𝟙 _ from (algSpec (CommRingCat.of ℂ)).map_id _,
    Category.id_comp] at e
  rw [e,forget_value,Category.id_comp]

abbrev schemeIso := (Over.forget _).mapIso (identify hm)

theorem onto_open : IsOpenImmersion (onto hm q).left := by
  change IsOpenImmersion (((atlas hm).into ⟨T,q⟩).left ≫ (schemeIso hm).hom)
  infer_instance

theorem local_flat : AlgebraicGeometry.Flat ((onto hm q).left ≫ (Models.projection hm).left) := by
  change AlgebraicGeometry.Flat (onto hm q ≫ Models.projection hm).left
  rw [square]
  change AlgebraicGeometry.Flat ((send (foot hm q)).left ≫ (baseChart T).left)
  let := flat hm q
  let := base_open T
  infer_instance

theorem projection_flat : AlgebraicGeometry.Flat (Models.projection hm).left := by
  rw [← MorphismProperty.cancel_left_of_respectsIso
    (P:=@AlgebraicGeometry.Flat) (schemeIso hm).hom]
  apply IsZariskiLocalAtSource.of_openCover (atlas hm).gluedData.openCover
  rintro ⟨T,q⟩
  rw [← Category.assoc]
  exact local_flat hm q

theorem projection_finitely_presented :
    LocallyOfFinitePresentation (Models.projection hm).left := by
  let := projection_proper hm
  let := locally_noetherian m
  infer_instance

end Window

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
