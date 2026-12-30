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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.Criterion
public import Mathlib.AlgebraicGeometry.Noetherian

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

variable {m : ℕ} (hm : 2 ≤ m)

theorem compact (m : ℕ) : CompactSpace (M m).left := by
  let U (i : TreeIndex m) := Set.range ((coarse m).into i).left
  have c (i : TreeIndex m) : IsCompact (U i) :=
    by
      let := (inferInstanceAs (CompactSpace (Spec (CommRingCat.of (Slice.Ring (tree i) 1)))) :
        CompactSpace (space ((coarse m).U i)).left)
      exact isCompact_range ((coarse m).into i).left.continuous
  have e : Set.univ = ⋃ i : TreeIndex m, U i := by
    symm
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i,y,h⟩ := (coarse m).jointly x
    exact Set.mem_iUnion.mpr ⟨i,y,h⟩
  let := tree_finite m
  exact ⟨e.symm ▸ isCompact_iUnion c⟩

theorem finite_type (m : ℕ) : LocallyOfFiniteType (M m).hom := by
  apply IsZariskiLocalAtSource.of_openCover (coarse m).gluedData.openCover
  intro i
  change LocallyOfFiniteType (((coarse m).into i).left ≫ (M m).hom)
  rw [Over.w]
  let R := Slice.Ring (tree i) 1
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
  apply HasRingHomProperty.Spec_iff.mpr
  exact RingHom.finiteType_algebraMap.mpr (inferInstanceAs (Algebra.FiniteType ℂ R))

theorem locally_noetherian (m : ℕ) : IsLocallyNoetherian (M m).left := by
  let := finite_type m
  exact LocallyOfFiniteType.isLocallyNoetherian (M m).hom

include hm in
theorem proper : IsProper (M m).hom := by
  let := compact m
  let := locally_noetherian m
  let := finite_type m
  have : QuasiCompact (M m).hom :=
    HasAffineProperty.iff_of_isAffine.mpr (compact m)
  exact IsProper.of_valuativeCriterion (M m).hom (criterion hm)

theorem projection_proper : IsProper (projection hm).left := by
  let := proper hm
  have : IsProper ((projection hm).left ≫ (M m).hom) :=
    (Over.w (projection hm)).symm ▸ proper (next hm)
  exact IsProper.of_comp (projection hm).left (M m).hom

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
