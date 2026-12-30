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

public import LeanK6.Moduli.UniversalCurve.Components.ProjectionIsomorphism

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

variable {p' : D ⟶ B} {s' : Option (Fin m) → (B ⟶ D)}
variable (sec' : ∀ i, s' i ≫ p' = 𝟙 B)
variable (x' : B ⟶ M m) (f' : D ⟶ C m)
variable (u' : IsPullback p' f' x' (Models.projection hm))
variable (k' : ∀ i, s' i ≫ f' = x' ≫ Models.marking hm i)

include rigid u k u' k' sec in
theorem iso_unique (a b : A ≅ D)
    (ha : a.hom ≫ p' = p) (ka : ∀ i, s i ≫ a.hom = s' i)
    (hb : b.hom ≫ p' = p) (kb : ∀ i, s i ≫ b.hom = s' i) : a = b := by
  have c := (classifier_eq hm rigid sec x f u k x' f' u' k' a ha ka).2
  have d := (classifier_eq hm rigid sec x f u k x' f' u' k' b hb kb).2
  exact Iso.ext (u'.hom_ext (ha.trans hb.symm) (c.trans d.symm))

include rigid u k u' k' sec sec' in
theorem iso_iff :
    x = x' ↔ ∃! a : A ≅ D, a.hom ≫ p' = p ∧ ∀ i, s i ≫ a.hom = s' i := by
  constructor
  · intro h
    obtain ⟨a,b,c,_⟩ := exists_pointed_iso hm sec x f u k sec' x' f' u' k' h
    exact ⟨a,⟨b,c⟩,fun z v => iso_unique hm rigid sec x f u k x' f' u' k' z a v.1 v.2 b c⟩
  · rintro ⟨a,⟨b,c⟩,_⟩
    exact (classifier_eq hm rigid sec x f u k x' f' u' k' a b c).1

include rigid u k sec in
theorem rigid_family (e : A ≅ A) (b : e.hom ≫ p = p)
    (c : ∀ i, s i ≫ e.hom = s i) : e.hom = 𝟙 _ := by
  have z := iso_unique hm rigid sec x f u k x f u k e (.refl A) b c
    (Category.id_comp _) (fun i => Category.comp_id _)
  exact congrArg Iso.hom z

end ProjectionUnique

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
