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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.RecoveredDegree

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

namespace Classification

open Contraction Components

variable {m : ℕ} {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable (C : Contraction.System p s) (hm : 2 ≤ m)
variable {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]
variable {t : space (spec K) ⟶ B} {d : Data m K} (D : PresentedFiber p t d)

theorem degreeOf (x : B ⟶ M m)
    (u : IsPullback p (C.comparison.universal hm) x (Models.projection hm)) : DegreeOne C := by
  intro K _ _ _ t
  obtain ⟨d,k⟩ := trivialize (classify hm (spec K) (t ≫ x))
  have a : t ≫ x = FamilyOf.base (X:=spec K) hm d := by
    rw [FamilyOf.base,k,Equiv.symm_apply_apply]
  obtain ⟨j,b,c⟩ := u.exists_lift (Geometry.π hm d ≫ t) (FamilyOf.total (X:=spec K) hm d)
    (by rw [Category.assoc,a]; exact Pull.square _ _)
  have e : IsPullback j (Geometry.π hm d) p t := by
    apply IsPullback.flip
    refine IsPullback.of_bot ?_ b.symm u
    rw [a,c]
    exact IsPullback.of_hasPullback _ _
  exact ⟨TestLines.recovered hm j e,TestLines.splits_of_model C hm j e c⟩

open Contraction.FromData

theorem universal_degreeOne : DegreeOne (system hm) := by
  apply degreeOf _ hm (𝟙 _)
  have u : (system hm).comparison.universal hm = 𝟙 _ := by
    apply over_test
    intro X a
    apply (sections hm X).injective
    rw [Comparison.moving_test,moving_eq,Category.comp_id]
  rw [u]
  apply IsPullback.of_vert_isIso
  constructor
  rw [Category.id_comp,Category.comp_id]

variable [Flat p.left] [LocallyOfFinitePresentation p.left] [IsProper p.left]

theorem degreeOne_iff : DegreeOne C ↔
    IsPullback p (C.comparison.universal hm) (C.comparison.classifier hm) (Models.projection hm) := by
  refine ⟨fun h => ?_,degreeOf C hm _⟩
  exact IsPullback.of_iso_pullback ⟨C.comparison.square hm⟩ (identify C hm h)
    (C.comparison.over hm) (C.comparison.total hm)

end Classification

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
