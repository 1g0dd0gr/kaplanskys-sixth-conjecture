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

public import LeanK6.Moduli.UniversalCurve.StableFamilies.SchemeMap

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


open Universal

variable {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)

abbrev M (m : ℕ) : SchemeOver := (coarse m).scheme

theorem descent (m : ℕ) : Presieve.IsSheaf etaleTopology (presheaf m) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp (sheaf m)

def classify (X : Site) : (space X ⟶ M m) ≃ CrossRatios m X :=
  (coarse m).represent (descent m) (coarse_cover hm) X

theorem classify_natural (u : space X ⟶ M m) (f : Y ⟶ X) :
    classify hm Y (send f ≫ u) = pull f (classify hm X u) :=
  (coarse m).represent_natural (descent m) (coarse_cover hm) u f

theorem classify_chart (i : TreeIndex m) (a : X ⟶ baseAt (tree i)) :
    classify hm X (send a ≫ (coarse m).into i) = entry (tree i) a :=
  (coarse m).represent_chart i (descent m) (coarse_cover hm) a

theorem lift_natural (x : CrossRatios m X) (f : Y ⟶ X) :
    (classify hm Y).symm (pull f x) = send f ≫ (classify hm X).symm x := by
  apply (classify hm Y).injective
  rw [classify_natural,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

variable (w : ∀ {X : Site}, CrossRatios m X → CrossRatios n X)
variable (e : ∀ {X Y : Site} (x : CrossRatios m X) (f : Y ⟶ X), w (pull f x) = pull f (w x))

def morphism : M m ⟶ M n :=
  (coarse m).byPoints (fun {X} u => (classify hn X).symm (w (classify hm X u)))
    (by intro X Y u f; rw [classify_natural,e,lift_natural])

theorem classify_morphism (u : space X ⟶ M m) :
    classify hn X (u ≫ morphism hm hn w e) = w (classify hm X u) := by
  rw [morphism,Atlas.byPoints_apply,Equiv.apply_symm_apply]
  intro X Y u f
  rw [classify_natural,e,lift_natural]

abbrev C (m : ℕ) : SchemeOver := M (m+1)

theorem next (hm : 2 ≤ m) : 2 ≤ m+1 := Nat.le_succ_of_le hm

def projection : C m ⟶ M m :=
  morphism (next hm) hm Universal.forget (fun x f => Universal.forget_pull x f)

def sections (X : Site) : (space X ⟶ C m) ≃ Sections m X :=
  (classify (next hm) X).trans (oneMore m X).symm

theorem oneMore_sections (u : space X ⟶ C m) :
    oneMore m X (sections hm X u) = classify (next hm) X u :=
  (oneMore m X).apply_symm_apply _

theorem natural (u : space X ⟶ C m) (f : Y ⟶ X) :
    sections hm Y (send f ≫ u) = restrict f (sections hm X u) := by
  apply (oneMore m Y).injective
  rw [oneMore_restrict,oneMore_sections,oneMore_sections,classify_natural]

theorem forget (u : space X ⟶ C m) :
    classify hm X (u ≫ projection hm) = Universal.forget (classify (next hm) X u) :=
  classify_morphism _ _ _ _ _

theorem projects (u : space X ⟶ C m) :
    classify hm X (u ≫ projection hm) = Universal.projection (sections hm X u) := by
  rw [forget,← oneMore_sections,projection_eq]

def marking (i : Option (Fin m)) : M m ⟶ C m :=
  morphism hm (next hm) (fun x => oneMore m _ (mark i x))
    (by intro X Y x f; rw [mark_restrict,oneMore_restrict])

theorem marked (i : Option (Fin m)) (u : space X ⟶ M m) :
    sections hm X (u ≫ marking hm i) = mark i (classify hm X u) := by
  apply (oneMore m X).injective
  rw [oneMore_sections,marking,classify_morphism]
  intro X Y x f
  rw [mark_restrict,oneMore_restrict]

@[reassoc]
theorem isSection (i : Option (Fin m)) : marking hm i ≫ projection hm = 𝟙 (M m) := by
  apply (coarse m).maps_ext
  intro j
  apply (classify hm _).injective
  rw [← Category.assoc,projects,marked,mark_projects,Category.comp_id]

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
