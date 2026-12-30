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

public import LeanK6.Moduli.UniversalCurve.Components.ProjectionFamily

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

variable {E : SchemeOver}

variable {p' : D ⟶ E} {s' : Option (Fin m) → (E ⟶ D)}
variable (sec' : ∀ i, s' i ≫ p' = 𝟙 E)
variable (x' : E ⟶ M m) (f' : D ⟶ C m)
variable (u' : IsPullback p' f' x' (Models.projection hm))
variable (k' : ∀ i, s' i ≫ f' = x' ≫ Models.marking hm i)

variable (w : B ⟶ E)
include rigid u k u' k' sec

theorem cartesian_eq (z : A ⟶ D) (b : IsPullback p z w p')
    (c : ∀ i, s i ≫ z = w ≫ s' i) :
    x = w ≫ x' ∧ f = z ≫ f' := by
  apply unique_family hm rigid sec x f u k (w ≫ x') (z ≫ f') (b.paste_vert u')
  intro i
  rw [← Category.assoc,c,Category.assoc,k',Category.assoc]

include sec' in
theorem cartesian_iff :
    x = w ≫ x' ↔ ∃! z : A ⟶ D, IsPullback p z w p' ∧ ∀ i, s i ≫ z = w ≫ s' i := by
  constructor
  · intro h
    obtain ⟨z,r,l⟩ := u'.exists_lift (p ≫ w) f (by rw [Category.assoc,← h,u.w])
    refine ⟨z,⟨?_,?_⟩,?_⟩
    · apply IsPullback.of_bot _ r.symm u'
      rw [← h,l]
      exact u
    · intro i
      apply u'.hom_ext
      · rw [Category.assoc,r,← Category.assoc,sec,Category.id_comp,Category.assoc,sec',Category.comp_id]
      · rw [Category.assoc,l,k,Category.assoc,k',h,Category.assoc]
    · rintro y ⟨b,c⟩
      have a := (cartesian_eq hm rigid sec x f u k x' f' u' k' w y b c).2
      exact u'.hom_ext (b.w.symm.trans r.symm) (a.symm.trans l.symm)
  · rintro ⟨z,⟨b,c⟩,_⟩
    exact (cartesian_eq hm rigid sec x f u k x' f' u' k' w z b c).1

end ProjectionUnique

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
