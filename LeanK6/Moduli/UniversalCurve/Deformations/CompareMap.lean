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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.FamilyComparison
public import LeanK6.Moduli.UniversalCurve.StableFamilies.RecognizeFiber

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

def classifier : B ⟶ M m :=
  AffineCover.byAffine (fun {X} u => (classify hm X).symm (R.base u)) (by
    intro X Y u f
    rw [R.base_pull,lift_natural])

theorem base_test (u : space X ⟶ B) :
    classify hm X (u ≫ R.classifier hm) = R.base u := by
  rw [classifier,AffineCover.byAffine_apply,Equiv.apply_symm_apply]
  intro X Y u f
  rw [R.base_pull,lift_natural]

def universal : A ⟶ C m :=
  AffineCover.byAffine (fun {X} u => (sections hm X).symm (R.moving u)) (by
    intro X Y u f
    apply (sections hm Y).injective
    rw [natural,Equiv.apply_symm_apply,Equiv.apply_symm_apply,R.moving_pull])

theorem moving_test (u : space X ⟶ A) :
    sections hm X (u ≫ R.universal hm) = R.moving u := by
  rw [universal,AffineCover.byAffine_apply,Equiv.apply_symm_apply]
  intro X Y u f
  apply (sections hm Y).injective
  rw [natural,Equiv.apply_symm_apply,Equiv.apply_symm_apply,R.moving_pull]

theorem square : p ≫ R.classifier hm = R.universal hm ≫ Models.projection hm := by
  apply over_test
  intro X u
  apply (classify hm X).injective
  rw [← Category.assoc,R.base_test,← Category.assoc,projects,R.moving_test,R.forget]

def morphism : A ⟶ Pull.curve hm (R.classifier hm) :=
  pullback.lift p (R.universal hm) (R.square hm)

theorem over : R.morphism hm ≫ Pull.π hm (R.classifier hm) = p :=
  pullback.lift_fst _ _ _

theorem total : R.morphism hm ≫ Pull.total hm (R.classifier hm) = R.universal hm :=
  pullback.lift_snd _ _ _

theorem marks (s : Option (Fin m) → (B ⟶ A)) (h : ∀ i, s i ≫ p = 𝟙 B)
    (k : R.Marked s) (i : Option (Fin m)) :
    s i ≫ R.morphism hm = Pull.mark hm (R.classifier hm) i := by
  apply pullback.hom_ext
  · change _ ≫ Pull.π hm _ = _ ≫ Pull.π hm _
    rw [Category.assoc,R.over,h,Pull.mark_base]
  · change _ ≫ Pull.total hm _ = _ ≫ Pull.total hm _
    rw [Category.assoc,R.total,Pull.mark_total]
    apply over_test
    intro X u
    apply (sections hm X).injective
    rw [← Category.assoc,R.moving_test,k,← Category.assoc,marked,R.base_test]

end Comparison

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
