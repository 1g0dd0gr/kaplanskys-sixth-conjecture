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

public import LeanK6.Moduli.RootStacks.Ratios.Canonical

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 45000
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
variable [Fact (2 ≤ m)]

def representative (x : Discrete (CrossRatios m S)) (f : T ⟶ S) :
    chartRep ((restrictRatios m f).obj x) ⟶ (chartRep x).restrict f :=
  Ordinary.descend ((Family.eq_iff _ _).mp ((chartRep_value ((restrictRatios m f).obj x)).trans
    (congrArg (pull f) (chartRep_value x)).symm))

def liftRes (x : Discrete (CrossRatios m S)) (f : T ⟶ S) :
    (bundle m 1 T).obj (chartRep ((restrictRatios m f).obj x)) ≅
      ((bundle m 1 S).obj (chartRep x)).restrict f :=
  (bundle m 1 T).mapIso (asIso (representative x f))

def through {A B C D : Bundle m T} (a : A ≅ B) (b : B ≅ C) (c : D ≅ C) : A ≅ D :=
  a ≪≫ b ≪≫ c.symm

omit [Fact (2 ≤ m)] in
theorem through_eq {A B C D : Bundle m T} (a : A ≅ B) (b : B ≅ C) (c : D ≅ C) :
    (through a b c).hom ≫ c.hom = a.hom ≫ b.hom := by
  change (a.hom ≫ b.hom ≫ c.inv) ≫ c.hom = _
  rw [Category.assoc,Category.assoc,c.inv_hom_id,Category.comp_id]

abbrev presentationAt (x : Discrete (CrossRatios m S)) :
    (canonical m S).obj x ≅ (bundle m 1 S).obj (chartRep x) := (presentedIso m S).app x

def restrictIso {A B : Bundle m S} (p : A ≅ B) (f : T ⟶ S) :
    A.restrict f ≅ B.restrict f := (Section.pull (atlas m) f).mapIso p

omit [Fact (2 ≤ m)] in
theorem restrictIso_hom {A B : Bundle m S} (p : A ≅ B) (f : T ⟶ S) :
    (restrictIso p f).hom = p.hom.restrict f := rfl

omit [Fact (2 ≤ m)] in
theorem restrictIso_id {A B : Bundle m S} (p : A ≅ B) :
    (restrictIso p (𝟙 S)).hom = p.hom := rfl

omit [Fact (2 ≤ m)] in
theorem restrictIso_comp {A B : Bundle m S} (p : A ≅ B) (f : T ⟶ S) (g : U ⟶ T) :
    (restrictIso p (g ≫ f)).hom = (restrictIso p f).hom.restrict g := rfl

abbrev presentationRes (x : Discrete (CrossRatios m S)) (f : T ⟶ S) :
    ((canonical m S).obj x).restrict f ≅ ((bundle m 1 S).obj (chartRep x)).restrict f :=
  restrictIso (presentationAt x) f

def comparisonRes (x : Discrete (CrossRatios m S)) (f : T ⟶ S) :
    (canonical m T).obj ((restrictRatios m f).obj x) ≅
      ((canonical m S).obj x).restrict f :=
  through (presentationAt ((restrictRatios m f).obj x)) (liftRes x f)
    (presentationRes x f)

theorem compare_square (x : Discrete (CrossRatios m S)) (f : T ⟶ S) :
    (comparisonRes x f).hom ≫ (presentationRes x f).hom =
      (presentationAt ((restrictRatios m f).obj x)).hom ≫ (liftRes x f).hom :=
  through_eq (presentationAt ((restrictRatios m f).obj x)) (liftRes x f)
    (presentationRes x f)

def canonicalRes (m : ℕ) [Fact (2 ≤ m)] (f : T ⟶ S) :
    restrictRatios m f ⋙ canonical m T ≅ canonical m S ⋙ Section.pull (atlas m) f :=
  Discrete.natIso fun x => comparisonRes x f

theorem compare_natural {x y : Discrete (CrossRatios m S)} (p : x ⟶ y) (f : T ⟶ S) :
    (canonical m T).map ((restrictRatios m f).map p) ≫ (comparisonRes y f).hom =
      (comparisonRes x f).hom ≫ ((canonical m S).map p).restrict f :=
  (canonicalRes m f).hom.naturality p

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
