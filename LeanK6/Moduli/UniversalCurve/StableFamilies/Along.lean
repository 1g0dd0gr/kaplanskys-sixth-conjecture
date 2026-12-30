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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.PullFamily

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

variable {A B D : SchemeOver}

abbrev Along (a : B ⟶ A) (v : space X ⟶ A) := {u : space X ⟶ B // u ≫ a = v}

namespace Along

variable {a : B ⟶ A} {v : space X ⟶ A}

def restrict (u : Along a v) (f : Y ⟶ X) : Along a (send f ≫ v) :=
  ⟨send f ≫ u.val,by rw [Category.assoc,u.property]⟩

def comp {b : D ⟶ A} (u : Along a v) (g : B ⟶ D) (e : g ≫ b = a) : Along b v :=
  ⟨u.val ≫ g,by rw [Category.assoc,e,u.property]⟩

end Along

namespace Pull

variable {m : ℕ} (hm : 2 ≤ m) (x : A ⟶ M m) (v : space X ⟶ A)
variable {p : CrossRatios m X} (e : classify hm X (v ≫ x) = p)

def lift (s : Fiber p) : Along (π hm x) v :=
  ⟨pullback.lift v ((sections hm X).symm s.val) (by
    apply (classify hm X).injective
    rw [e,projects,Equiv.apply_symm_apply,s.property]),pullback.lift_fst _ _ _⟩

theorem lift_total (s : Fiber p) :
    (lift hm x v e s).val ≫ total hm x = (sections hm X).symm s.val :=
  pullback.lift_snd _ _ _

def test : Along (π hm x) v ≃ Fiber p where
  toFun u := ⟨sections hm X (u.val ≫ total hm x),by
    rw [← projects,Category.assoc,← square,← Category.assoc,u.property,e]⟩
  invFun := lift hm x v e
  left_inv := by
    intro u
    apply Subtype.ext
    apply pullback.hom_ext
    · exact (lift _ _ _ _ _).property.trans u.property.symm
    · rw [lift_total]
      exact (sections hm X).symm_apply_apply _
  right_inv := by
    intro z
    apply Subtype.ext
    change sections hm X ((lift hm x v e z).val ≫ total hm x) = z.val
    rw [lift_total,Equiv.apply_symm_apply]

theorem test_mark (i : Option (Fin m)) :
    test hm x v e ⟨v ≫ mark hm x i,by rw [Category.assoc,mark_base,Category.comp_id]⟩ =
      Universal.point p i := by
  apply Subtype.ext
  change sections hm X ((v ≫ mark hm x i) ≫ total hm x) = Universal.mark i p
  rw [Category.assoc,mark_total,← Category.assoc,marked,e]

theorem test_restrict (u : Along (π hm x) v) (f : Y ⟶ X)
    (g : classify hm Y ((send f ≫ v) ≫ x) = pull f p) :
    test hm x _ g (u.restrict f) = Universal.pullback f (test hm x v e u) := by
  apply Subtype.ext
  change sections hm Y ((send f ≫ u.val) ≫ total hm x) =
    Universal.restrict f (sections hm X (u.val ≫ total hm x))
  rw [Category.assoc,natural]

theorem marks_distinct [Nontrivial X.unop] : Function.Injective
    (fun i : Option (Fin m) => v ≫ mark hm x i) := by
  intro i j h
  apply disjoint (S:=X) hm (classify hm X (v ≫ x))
  rw [← test_mark hm x v rfl,← test_mark hm x v rfl]
  exact congrArg (test hm x v rfl) (Subtype.ext h)

end Pull

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
