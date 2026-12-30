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

public import LeanK6.Moduli.RootStacks.Ratios.ProblemPull
public import LeanK6.Moduli.RootStacks.Ratios.RootsPull

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 40000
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

section
variable {A : Type 1} [Category.{1} A] {F G : A ⥤ LineBundleRootData m r S}

def plainNat (D : ∀ X : A, PlainIso (F.obj X) (G.obj X))
    (h : ∀ {X Y : A} (p : X ⟶ Y),
      F.map p ≫ (D Y).iso.hom = (D X).iso.hom ≫ G.map p) : F ≅ G :=
  NatIso.ofComponents (fun X => (D X).iso) h

theorem plainNat_right (D : ∀ X : A, PlainIso (F.obj X) (G.obj X))
    (h : ∀ {X Y : A} (p : X ⟶ Y),
      F.map p ≫ (D Y).iso.hom = (D X).iso.hom ≫ G.map p) (X : A) :
    IdentityOn ((plainNat D h).hom.app X).right :=
  (D X).onRight

end

theorem identify_comm (f : T ⟶ S) {X Y : Section (roots m r) S} (p : X ⟶ Y) :
    (Section.pull (roots m r) f ⋙ interpret m r T).map p ≫ (identifyData Y f).iso.hom =
      (identifyData X f).iso.hom ≫ (interpret m r S ⋙ restrictProblem m r f).map p := by
  apply CommaMorphism.ext
  · exact Ordinary.thin _ _
  · exact (Category.comp_id ((bundle m r T).map (p.restrict f))).trans
      (Category.id_comp ((bundle m r T).map (p.restrict f))).symm

def interpretRes (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (f : T ⟶ S) :
    Section.pull (roots m r) f ⋙ interpret m r T ≅ interpret m r S ⋙ restrictProblem m r f :=
  plainNat (fun X => identifyData X f) (identify_comm f)

def baseArrow (X : Section (roots m 1) S) :
    (canonical m S).obj ((forget m 1 S).obj X) ⟶ (bundle m 1 S).obj X :=
  (presentationAt ((forget m 1 S).obj X)).hom ≫ (bundle m 1 S).map (select X)

theorem canonical_eq (X : Section (roots m 1) S) :
    (canonicalIso m S).hom.app X = baseArrow X := by
  let a := (presentationAt ((forget m 1 S).obj X)).hom
  change a ≫ 𝟙 _ ≫ (bundle m 1 S).map (select X) ≫ 𝟙 _ ≫ 𝟙 _ = _
  rw [Category.id_comp,Category.id_comp,Category.comp_id]
  rfl

theorem sheafBase_eq (Z : LineBundleRootData m r S) :
    ((sheafBase m r S).obj Z).hom = baseArrow Z.left ≫ Z.hom := by
  change (canonicalIso m S).hom.app Z.left ≫ Z.hom ≫ (𝟙 _ ≫ 𝟙 _) = _
  rw [Category.id_comp,Category.comp_id,canonical_eq]

theorem lift_select_res (X : Section (roots m 1) S) (f : T ⟶ S) :
    (bundle m 1 T).map (select (X.restrict f)) =
      (liftRes ((forget m 1 S).obj X) f).hom ≫
        ((bundle m 1 S).map (select X)).restrict f := by
  let a := representative ((forget m 1 S).obj X) f
  let b := (select X).restrict f
  have e : select (X.restrict f) = a ≫ b := Ordinary.thin _ _
  exact (congrArg ((bundle m 1 T).map) e).trans ((bundle m 1 T).map_comp a b)

theorem select_res (X : Section (roots m 1) S) (f : T ⟶ S) :
    baseArrow (X.restrict f) = (comparisonRes ((forget m 1 S).obj X) f).hom ≫
      (baseArrow X).restrict f := by
  let x := (forget m 1 S).obj X
  let a := (presentationAt ((restrictRatios m f).obj x)).hom
  let c := (comparisonRes x f).hom
  let u := (bundle m 1 S).map (select X)
  let v := (presentationAt x).hom
  let G := Section.pull (atlas m) f
  change a ≫ (bundle m 1 T).map (select (X.restrict f)) = _
  rw [lift_select_res,← Category.assoc]
  exact (congrArg (· ≫ G.map u) (compare_square x f).symm).trans
    ((Category.assoc c (G.map v) (G.map u)).trans (congrArg (c ≫ ·) (G.map_comp v u).symm))

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
