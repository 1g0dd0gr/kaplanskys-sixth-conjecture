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
public import LeanK6.Divisibility.ProductCategories.RepUniversalMatrix
public import Mathlib.CategoryTheory.Products.Basic

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter.Universal
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
open CategoryTheory.Prod
open scoped TensorProduct

variable (k : Type) [Field k] [Linear k C] [Linear k D]

structure Bilinear (F : C × C ⥤ D) : Prop where
  addLeft (Y : C) : (sectL C Y ⋙ F).Additive
  linearLeft (Y : C) : (sectL C Y ⋙ F).Linear k
  addRight (X : C) : (sectR X C ⋙ F).Additive
  linearRight (X : C) : (sectR X C ⋙ F).Linear k

def purePair (k : Type) [Field k] (C : Type 1) [Category.{0} C] [Preadditive C] [Linear k C] : C × C ⥤ Pair k C where
  obj X := ⟨X.1, X.2⟩
  map f := f.1 ⊗ₜ[k] f.2
  map_id _ := rfl
  map_comp {X Y Z} f g :=
    (Pair.compose_pure (X := ⟨X.1, X.2⟩) (Y := ⟨Y.1, Y.2⟩) (Z := ⟨Z.1, Z.2⟩)
      f.1 f.2 g.1 g.2).symm

theorem pureBilinear : Bilinear k (purePair k C) where
  addLeft Y := ⟨by
    intro X X' f g
    exact TensorProduct.add_tmul f g (𝟙 Y)⟩
  linearLeft Y := ⟨by
    intro X X' f r
    exact (TensorProduct.smul_tmul' r f (𝟙 Y)).symm⟩
  addRight X := ⟨by
    intro Y Y' f g
    exact TensorProduct.tmul_add (𝟙 X) f g⟩
  linearRight X := ⟨by
    intro Y Y' f r
    exact TensorProduct.tmul_smul (R := k) r (𝟙 X) f⟩

variable {k}

theorem Bilinear.comp {B : Type 1} [Category.{0} B] [Preadditive B] [Linear k B]
    {F : C × C ⥤ B} (h : Bilinear k F) (G : B ⥤ D) [G.Additive] [G.Linear k] :
    Bilinear k (F ⋙ G) where
  addLeft Y := by
    let := h.addLeft Y
    exact inferInstanceAs (((sectL C Y ⋙ F) ⋙ G).Additive)
  linearLeft Y := by
    let := h.linearLeft Y
    exact inferInstanceAs (((sectL C Y ⋙ F) ⋙ G).Linear k)
  addRight X := by
    let := h.addRight X
    exact inferInstanceAs (((sectR X C ⋙ F) ⋙ G).Additive)
  linearRight X := by
    let := h.linearRight X
    exact inferInstanceAs (((sectR X C ⋙ F) ⋙ G).Linear k)

namespace Bilinear

variable {F : C × C ⥤ D} (h : Bilinear k F)

def homAction (X Y : Pair k C) :
    Pair.Space X Y →ₗ[k] (F.obj (X.left, X.right) ⟶ F.obj (Y.left, Y.right)) := by
  letI := h.addLeft X.right
  letI := h.linearLeft X.right
  letI := h.addRight Y.left
  letI := h.linearRight Y.left
  exact (TensorProduct.lift
    (Linear.comp (S := k) (F.obj (X.left, X.right)) (F.obj (Y.left, X.right))
      (F.obj (Y.left, Y.right)))).comp (TensorProduct.map
        ((sectL C X.right ⋙ F).mapLinearMap k (X := X.left) (Y := Y.left))
        ((sectR Y.left C ⋙ F).mapLinearMap k (X := X.right) (Y := Y.right)))

theorem homAction_pure {X Y : Pair k C} (f : X.left ⟶ Y.left) (g : X.right ⟶ Y.right) :
    h.homAction X Y (f ⊗ₜ[k] g) = F.map (f ×ₘ g) := by
  simp only [homAction, LinearMap.comp_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul]
  change F.map (f ×ₘ 𝟙 X.right) ≫ F.map (𝟙 Y.left ×ₘ g) = _
  rw [← F.map_comp, prod_comp]
  simp only [Category.comp_id, Category.id_comp]

theorem homAction_comp (X Y Z : Pair k C) (f : Pair.Space X Y) (g : Pair.Space Y Z) :
    h.homAction X Z (Pair.compose X Y Z f g) =
      h.homAction X Y f ≫ h.homAction Y Z g := by
  induction f using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, add_comp]
  | tmul a b =>
    induction g using TensorProduct.inductionOn with
    | add c d hc hd => rw [map_add, map_add, hc, hd, map_add, comp_add]
    | tmul c d =>
      simp only [Pair.compose_pure, homAction_pure, ← F.map_comp, prod_comp]

def extend : Pair k C ⥤ D where
  obj X := F.obj (X.left, X.right)
  map {X Y} f := h.homAction X Y f
  map_id X := (h.homAction_pure (X := X) (Y := X) (𝟙 X.left) (𝟙 X.right)).trans
    (F.map_id (X.left, X.right))
  map_comp {X Y Z} := h.homAction_comp X Y Z

instance : h.extend.Additive where
  map_add {X Y} {f g} := (h.homAction X Y).map_add f g

instance : h.extend.Linear k where
  map_smul {X Y} f r := (h.homAction X Y).map_smul r f

def restrictIso : purePair k C ⋙ h.extend ≅ F :=
  NatIso.ofComponents (fun X => Iso.refl _) (by
    intro X Y f
    refine (Category.comp_id ((purePair k C ⋙ h.extend).map f)).trans
      (Eq.trans ?_ (Category.id_comp (F.map f)).symm)
    exact h.homAction_pure (X := (purePair k C).obj X) (Y := (purePair k C).obj Y) f.1 f.2)

end Bilinear

variable {F G : Pair k C ⥤ D}

def pairNat [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    (a : purePair k C ⋙ F ⟶ purePair k C ⋙ G) : F ⟶ G where
  app X := a.app (X.left, X.right)
  naturality {X Y} f := by
    change Pair.Space X Y at f
    induction f using TensorProduct.inductionOn with
    | tmul u v => exact a.naturality (u ×ₘ v)
    | add u v hu hv =>
      rw [F.map_add, G.map_add, add_comp, comp_add, hu, hv]

end LeanK6.Divisibility.ProductCenter.Universal
end
