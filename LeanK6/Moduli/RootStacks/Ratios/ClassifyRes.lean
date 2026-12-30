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

public import LeanK6.Moduli.RootStacks.Ratios.BaseChange

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 38000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open Finset Topology Filter


open CategoryTheory Opposite Bicategory Algebraic.Fibered RootComparison.Etale

variable {m r : ℕ} {S T U V : Site}


namespace Line
variable [Fact (2 ≤ m)] [NeZero r]

theorem base_res_eq (Z : LineBundleRootData m r S) (f : T ⟶ S) :
    ((sheafBase m r T).obj ((restrictProblem m r f).obj Z)).hom =
      ((restrictRoots m r f).obj ((sheafBase m r S).obj Z)).hom := by
  rw [sheafBase_eq]
  change baseArrow (Z.left.restrict f) ≫ Z.hom.restrict f =
    (comparisonRes ((forget m 1 S).obj Z.left) f).hom ≫
      (((sheafBase m r S).obj Z).hom).restrict f
  rw [select_res,sheafBase_eq]
  let a := (comparisonRes ((forget m 1 S).obj Z.left) f).hom
  let u := baseArrow Z.left
  let g := Section.pull (atlas m) f
  exact (Category.assoc a (g.map u) (g.map Z.hom)).trans
    (congrArg (a ≫ ·) (g.map_comp u Z.hom).symm)

def base_res_iso (Z : LineBundleRootData m r S) (f : T ⟶ S) :
    (sheafBase m r T).obj ((restrictProblem m r f).obj Z) ≅
      (restrictRoots m r f).obj ((sheafBase m r S).obj Z) := by
  refine Comma.isoMk (Iso.refl _) (Iso.refl _) ?_
  rw [Iso.refl_hom,Iso.refl_hom,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,
    Category.id_comp,Category.comp_id]
  exact (base_res_eq Z f).symm

def sheafRes (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (f : T ⟶ S) :
    restrictProblem m r f ⋙ sheafBase m r T ≅
      sheafBase m r S ⋙ restrictRoots m r f :=
  NatIso.ofComponents (fun Z => base_res_iso Z f) (by
    intro X Y p
    apply root_ext
    exact (Category.comp_id (show X.right.restrict f ⟶ Y.right.restrict f from
      p.right.restrict f)).trans (Category.id_comp _).symm)

section
variable {A B C D E F : Type 1}
variable [Category.{1} A] [Category.{1} B] [Category.{1} C]
variable [Category.{1} D] [Category.{1} E] [Category.{1} F]
variable {s : A ⥤ B} {t : B ⥤ C} {u : D ⥤ E} {v : E ⥤ F}
variable {a : A ⥤ D} {b : B ⥤ E} {c : C ⥤ F}

def composeSquare (p : a ⋙ u ≅ s ⋙ b) (q : b ⋙ v ≅ t ⋙ c) :
    a ⋙ u ⋙ v ≅ (s ⋙ t) ⋙ c :=
  Functor.isoWhiskerRight p v ≪≫ Functor.isoWhiskerLeft s q

theorem composeSquare_app (p : a ⋙ u ≅ s ⋙ b) (q : b ⋙ v ≅ t ⋙ c) (X : A) :
    (composeSquare p q).hom.app X = v.map (p.hom.app X) ≫ q.hom.app (s.obj X) := rfl

end

def classifyRes (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (f : T ⟶ S) :
    Section.pull (roots m r) f ⋙ (classify m r T).functor ≅
      (classify m r S).functor ⋙ restrictRoots m r f :=
  composeSquare (interpretRes m r f) (sheafRes m r f)

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
