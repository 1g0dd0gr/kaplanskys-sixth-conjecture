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

variable {p' : D ⟶ B} {s' : Option (Fin m) → (B ⟶ D)}
variable (sec' : ∀ i, s' i ≫ p' = 𝟙 B)
variable (x' : B ⟶ M m) (f' : D ⟶ C m)
variable (u' : IsPullback p' f' x' (Models.projection hm))
variable (k' : ∀ i, s' i ≫ f' = x' ≫ Models.marking hm i)

include rigid u k u' k' sec in
theorem classifier_eq
    (e : A ≅ D) (b : e.hom ≫ p' = p) (c : ∀ i, s i ≫ e.hom = s' i) :
    x = x' ∧ e.hom ≫ f' = f := by
  have l : IsPullback p (e.hom ≫ f') x' (Models.projection hm) := by
    refine u'.of_iso' e (.refl _) (.refl _) (.refl _) ?_ ?_ ?_ ?_ <;> simp [b]
  have r (i) : s i ≫ e.hom ≫ f' = x' ≫ Models.marking hm i := by
    rw [← Category.assoc,c,k']
  obtain ⟨a,h⟩ := unique_family hm rigid sec x f u k x' (e.hom ≫ f') l r
  exact ⟨a,h.symm⟩

include u k u' k' sec sec' in
theorem exists_pointed_iso (e : x = x') :
    ∃ z : A ≅ D, z.hom ≫ p' = p ∧ (∀ i, s i ≫ z.hom = s' i) ∧ z.hom ≫ f' = f := by
  subst x'
  let z := u.isoPullback ≪≫ u'.isoPullback.symm
  have a : z.hom ≫ p' = p := by
    change (u.isoPullback.hom ≫ u'.isoPullback.inv) ≫ p' = p
    rw [Category.assoc,u'.isoPullback_inv_fst,u.isoPullback_hom_fst]
  have b : z.hom ≫ f' = f := by
    change (u.isoPullback.hom ≫ u'.isoPullback.inv) ≫ f' = f
    rw [Category.assoc,u'.isoPullback_inv_snd,u.isoPullback_hom_snd]
  refine ⟨z,a,?_,b⟩
  intro i
  apply u'.hom_ext
  · rw [Category.assoc,a,sec,sec']
  · rw [Category.assoc,b,k,k']

end ProjectionUnique

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
