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
public import LeanK6.Divisibility.ProductCategories.Core

@[expose] public section
noncomputable section
namespace LeanK6.Divisibility.ProductCenter.Universal
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]

section Linear

variable (k : Type) [Field k] [Linear k C] [Linear k D]

scoped instance matLinear : Linear k (Mat_ C) where
  homModule M N := inferInstanceAs (Module k (∀ i j, M.X i ⟶ N.X j))
  smul_comp M N P r f g := by
    apply Mat_.hom_ext
    intro i j
    change (∑ l, (r • f i l) ≫ g l j) = r • ∑ l, f i l ≫ g l j
    simp only [Linear.smul_comp, Finset.smul_sum]
  comp_smul M N P f r g := by
    apply Mat_.hom_ext
    intro i j
    change (∑ l, f i l ≫ (r • g l j)) = r • ∑ l, f i l ≫ g l j
    simp only [Linear.comp_smul, Finset.smul_sum]

scoped instance embeddingLinear : (Mat_.embedding C).Linear k where
  map_smul _ _ := rfl

scoped instance liftLinear [HasFiniteBiproducts D] (F : C ⥤ D) [F.Additive] [F.Linear k] :
    (Mat_.lift F).Linear k where
  map_smul {M N} f r := by
    apply biproduct.hom_ext
    intro j
    apply biproduct.hom_ext'
    intro i
    simp only [Mat_.lift_map, Linear.smul_comp, Linear.comp_smul,
      biproduct.matrix_π, biproduct.ι_desc]
    exact F.map_smul r (f i j)

end Linear

def inclusion (M : Mat_ C) (i : M.ι) : (Mat_.embedding C).obj (M.X i) ⟶ M :=
  biproduct.ι (fun j => (Mat_.embedding C).obj (M.X j)) i ≫ (Mat_.isoBiproductEmbedding M).inv

def projection (M : Mat_ C) (i : M.ι) : M ⟶ (Mat_.embedding C).obj (M.X i) :=
  (Mat_.isoBiproductEmbedding M).hom ≫ biproduct.π _ i

theorem total (M : Mat_ C) : ∑ i, projection M i ≫ inclusion M i = 𝟙 M := by
  simp only [inclusion, projection, Category.assoc]
  rw [← comp_sum]
  simp_rw [← Category.assoc]
  rw [← sum_comp, biproduct.total, Category.id_comp, Iso.hom_inv_id]

variable {F G : Mat_ C ⥤ D} [F.Additive] [G.Additive]

theorem byInclusions {M : Mat_ C} {X : D} {f g : F.obj M ⟶ X}
    (h : ∀ i, F.map (inclusion M i) ≫ f = F.map (inclusion M i) ≫ g) : f = g := by
  have hh : F.map (𝟙 M) ≫ f = F.map (𝟙 M) ≫ g := by
    rw [← total M, F.map_sum, sum_comp, sum_comp]
    simp only [Functor.map_comp, Category.assoc, h]
  simpa using hh

variable (a : Mat_.embedding C ⋙ F ⟶ Mat_.embedding C ⋙ G)

def matrixApp (M : Mat_ C) : F.obj M ⟶ G.obj M :=
  ∑ i, F.map (projection M i) ≫ a.app (M.X i) ≫ G.map (inclusion M i)

omit [F.Additive] in
theorem matrixApp_component {X : C} {M : Mat_ C} (h : (Mat_.embedding C).obj X ⟶ M) :
    F.map h ≫ matrixApp a M = a.app X ≫ G.map h := by
  calc
    _ = ∑ i, a.app X ≫ G.map (h ≫ projection M i ≫ inclusion M i) := by
      rw [matrixApp, comp_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hh : F.map (h ≫ projection M i) ≫ a.app (M.X i) =
          a.app X ≫ G.map (h ≫ projection M i) := by
        obtain ⟨u, hu⟩ := (Mat_.embedding C).map_surjective (h ≫ projection M i)
        rw [← hu]
        exact a.naturality u
      rw [← Category.assoc, ← F.map_comp, ← Category.assoc, hh, Category.assoc,
        ← G.map_comp, Category.assoc]
    _ = _ := by
      rw [← comp_sum, ← G.map_sum, ← comp_sum, total, Category.comp_id]

def matrixNat : F ⟶ G where
  app := matrixApp a
  naturality {M N} f := by
    apply byInclusions
    intro i
    rw [← Category.assoc, ← F.map_comp, matrixApp_component,
      ← Category.assoc, matrixApp_component, Category.assoc, G.map_comp]

theorem matrixNat_app (X : C) : (matrixNat a).app ((Mat_.embedding C).obj X) = a.app X := by
  have h := matrixApp_component a (𝟙 ((Mat_.embedding C).obj X))
  rw [F.map_id, G.map_id, Category.id_comp] at h
  exact h.trans (Category.comp_id (a.app X))

omit [G.Additive] in
theorem matrixNat_ext {a b : F ⟶ G}
    (h : ∀ X, a.app ((Mat_.embedding C).obj X) = b.app ((Mat_.embedding C).obj X)) :
    a = b := by
  apply NatTrans.ext
  funext M
  apply byInclusions
  intro i
  rw [a.naturality, b.naturality, h]

end LeanK6.Divisibility.ProductCenter.Universal
end
