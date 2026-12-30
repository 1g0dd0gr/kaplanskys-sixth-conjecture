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

public import LeanK6.Moduli.UniversalCurve.Components.PointedEquivalence

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry

namespace Pointed
variable {m : ℕ} {B B' B'' : SchemeOver}

variable {X : Pointed m B} {Y : Pointed m B'} {Z : Pointed m B''}
  {f : B ⟶ B'} {g : B' ⟶ B''} (hm : 2 ≤ m)

theorem unique_classification (X : Pointed m B) :
    ∃! x : B ⟶ M m, Nonempty (X ≅ family hm x) := by
  refine ⟨X.base hm,⟨reconstructed hm X⟩,?_⟩
  intro x u
  exact (family_base hm x).symm.trans ((iso_iff hm).mp u).symm

theorem classifies (x : B ⟶ M m) :
    Nonempty (X ≅ family hm x) ↔ X.base hm = x := by
  rw [iso_iff hm,family_base]

def change (hm : 2 ≤ m) (f : B ⟶ B') : Pointed m B' ⥤ Pointed m B where
  obj U := U.pull f
  map {U V} u := lift hm (by rw [pull_base,pull_base,base_eq hm u])
  map_id _ := thin hm _ _
  map_comp _ _ := thin hm _ _

def precompose (m : ℕ) (f : B ⟶ B') :
    Discrete (B' ⟶ M m) ⥤ Discrete (B ⟶ M m) :=
  Discrete.functor (fun y => Discrete.mk (f ≫ y))

def discreteIso {A : Type*} [Category A] {I : Type*}
    (F G : A ⥤ Discrete I) (h : ∀ x, (F.obj x).as = (G.obj x).as) : F ≅ G :=
  NatIso.ofComponents (fun x => Discrete.eqToIso (h x)) (fun _ => Subsingleton.elim _ _)

def isoFromBase {A : Type*} [Category A] (F G : A ⥤ Pointed m B)
    (h : ∀ a, (F.obj a).base hm = (G.obj a).base hm) : F ≅ G :=
  NatIso.ofComponents (fun x => isoOfEq hm (h x)) (fun _ => thin hm _ _)

theorem classifies_obj (X : Pointed m B) :
    ((equivalence m hm B).functor.obj X).as = X.base hm := rfl

theorem changed_obj (f : B ⟶ B') (Y : Pointed m B') :
    ((change hm f).obj Y).base hm = f ≫ Y.base hm := Y.pull_base f hm

theorem precompose_obj (f : B ⟶ B') (y : Discrete (B' ⟶ M m)) :
    ((precompose m f).obj y).as = f ≫ y.as := rfl

def natural (f : B ⟶ B') :
    change hm f ⋙ (equivalence m hm B).functor ≅
      (equivalence m hm B').functor ⋙ precompose m f := by
  refine discreteIso _ _ ?_
  intro U
  rw [Functor.comp_obj,Functor.comp_obj,precompose_obj,classifies_obj,changed_obj,classifies_obj]

def inverse_natural (f : B ⟶ B') :
    (equivalence m hm B').inverse ⋙ change hm f ≅
      precompose m f ⋙ (equivalence m hm B).inverse := by
  refine isoFromBase hm _ _ ?_
  intro y
  rw [Functor.comp_obj,Functor.comp_obj,changed_obj,inverse_base,inverse_base,precompose_obj]

def changeId : change hm (𝟙 B) ≅ 𝟭 (Pointed m B) := by
  refine isoFromBase hm _ _ ?_
  intro U
  rw [changed_obj,Category.id_comp,Functor.id_obj]

def changeComp (f : B ⟶ B') (g : B' ⟶ B'') :
    change hm (f ≫ g) ≅ change hm g ⋙ change hm f := by
  refine isoFromBase hm _ _ ?_
  intro U
  rw [Functor.comp_obj,changed_obj,changed_obj,changed_obj,Category.assoc]

include hm in
theorem coherence {A : Type*} [Category A] {F G : A ⥤ Pointed m B} (e k : F ≅ G) :
    e = k := by
  apply Iso.ext
  exact NatTrans.ext (funext fun _ => thin hm _ _)

end Pointed

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
