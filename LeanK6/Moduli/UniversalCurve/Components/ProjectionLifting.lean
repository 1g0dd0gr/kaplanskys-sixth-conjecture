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

public import LeanK6.Moduli.UniversalCurve.Fibers.GeometricFamily
public import LeanK6.Moduli.UniversalCurve.Components.ProjectionComparison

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

namespace ProjectionUnique

variable {m : ℕ} (hm : 2 ≤ m) (rigid : ProjectionUnique hm) {p : A ⟶ B} {s : Option (Fin m) → (B ⟶ A)}
variable (sec : ∀ i, s i ≫ p = 𝟙 B)
variable (x : B ⟶ M m) (f : A ⟶ C m)
variable (u : IsPullback p f x (Models.projection hm))
variable (k : ∀ i, s i ≫ f = x ≫ Models.marking hm i)

variable (x' : B ⟶ M m) (f' : A ⟶ C m)
variable (u' : IsPullback p f' x' (Models.projection hm))
variable (k' : ∀ i, s i ≫ f' = x' ≫ Models.marking hm i)

include rigid sec u k u' k'

open FamilyOf

theorem total_at (t : space X ⟶ B) (d d' : Data m X.unop)
    (w : t ≫ x = base hm d) (w' : t ≫ x' = base hm d')
    (j : curve hm d ⟶ A) (e : IsPullback j (π hm d) p t) (c : j ≫ f = total hm d) :
    j ≫ f = j ≫ f' := by
  obtain ⟨j',e',c'⟩ := model_at hm x' f' u' t d' w'
  obtain ⟨a,b,r⟩ := e'.exists_lift j (π hm d) e.w
  have g (i) : mark hm d i ≫ a = mark hm d' i := by
    apply e'.hom_ext
    · rw [Category.assoc,b,Change.agree hm sec x f u k d w j e c,
        Change.agree hm sec x' f' u' k' d' w' j' e' c']
    · rw [Category.assoc,r,FamilyOf.mark,FamilyOf.mark,FamilyOf.π,FamilyOf.π,Pull.mark_base,Pull.mark_base]
  have h (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K]
      (z : space (spec K) ⟶ curve hm d) :
      z ≫ a ≫ total hm d' = z ≫ total hm d := by
    let l := (z ≫ j) ≫ p
    let q : space (spec K) ⟶ Change.source p l := pullback.lift (z ≫ j) (𝟙 _) (by rw [Category.id_comp])
    have y : q ≫ Change.original p l = z ≫ j := pullback.lift_fst _ _ _
    rw [← c',← Category.assoc a,b,← c,← Category.assoc,← Category.assoc,← y,
      Category.assoc,Category.assoc,Change.total_geom hm sec x f u k x' f' u' k' l]
  rw [c,← compare_total hm rigid d d' a r g h,← c',← Category.assoc,b]

end ProjectionUnique

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
