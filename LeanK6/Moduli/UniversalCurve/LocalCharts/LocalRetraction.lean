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

public import LeanK6.Moduli.UniversalCurve.Fibers.FiberAtlas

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

namespace Retraction

variable {P Q L : Scheme.{0}} (f : P ⟶ Q) (g h c : Q ⟶ P)

def agrees (l : L ⟶ P) : Prop :=
  (l ≫ f ≫ g = l ∧ l ≫ f ≫ h = l ≫ f ≫ c) ∨
  (l ≫ f ≫ h = l ∧ l ≫ f ≫ g = l ≫ f ≫ c)

structure Local (f : P ⟶ Q) (x : P) where
  left : Q ⟶ P
  right : Q ⟶ P
  common : Q ⟶ P
  left_x : left (f x) = x
  right_x : right (f x) = x
  common_x : common (f x) = x
  domain : P.Opens
  mem : x ∈ domain
  pieces : ∀ y : P, y ∈ domain → ∃ (L : Scheme.{0}) (l : L ⟶ P), y ∈ Set.range l ∧
    agrees f left right common l

theorem evaluate {U W : P.Opens} {V : Q.Opens} (s : Γ(P, U))
    (a : W ≤ f ⁻¹ᵁ V) (b : V ≤ g ⁻¹ᵁ U) (l : L ⟶ P)
    (d : l ⁻¹ᵁ W ≤ (l ≫ f ≫ g) ⁻¹ᵁ U) :
    l.app W (f.appLE V W a (g.appLE U V b s)) =
      (l ≫ f ≫ g).appLE U (l ⁻¹ᵁ W) d s := by
  rw [← CommRingCat.comp_apply,← CommRingCat.comp_apply,
    l.app_eq_appLE,← Category.assoc,
    Scheme.Hom.appLE_comp_appLE,Scheme.Hom.appLE_comp_appLE]

theorem restricted {U W : P.Opens} (s : Γ(P, U)) (k : W ≤ U) (l : L ⟶ P)
    (d : l ⁻¹ᵁ W ≤ l ⁻¹ᵁ U) :
    l.app W (P.presheaf.map (homOfLE k).op s) = l.appLE U (l ⁻¹ᵁ W) d s := by
  rw [← CommRingCat.comp_apply,l.app_eq_appLE,Scheme.Hom.map_appLE]

theorem left_identity {U W : P.Opens} {V : Q.Opens} (s : Γ(P, U))
    (k : W ≤ U) (a : W ≤ f ⁻¹ᵁ V) (b : V ≤ g ⁻¹ᵁ U) (l : L ⟶ P)
    (e : l ≫ f ≫ g = l) :
    l.app W (f.appLE V W a (g.appLE U V b s)) =
      l.app W (P.presheaf.map (homOfLE k).op s) := by
  have d : l ⁻¹ᵁ W ≤ (l ≫ f ≫ g) ⁻¹ᵁ U := fun _ z => b (a z)
  rw [evaluate f g s a b l d]
  revert d
  rw [e]
  exact fun d => (restricted s k l d).symm

theorem right_identity {U W : P.Opens} {V : Q.Opens} (s : Γ(P, U))
    (a : W ≤ f ⁻¹ᵁ V) (b : V ≤ g ⁻¹ᵁ U) (b' : V ≤ c ⁻¹ᵁ U) (l : L ⟶ P)
    (e : l ≫ f ≫ g = l ≫ f ≫ c) :
    l.app W (f.appLE V W a (g.appLE U V b s)) =
      l.app W (f.appLE V W a (c.appLE U V b' s)) := by
  have d : l ⁻¹ᵁ W ≤ (l ≫ f ≫ g) ⁻¹ᵁ U := fun _ z => b (a z)
  rw [evaluate f g s a b l d]
  revert d
  rw [e]
  exact fun d => (evaluate f c s a b' l d).symm

end Retraction

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
