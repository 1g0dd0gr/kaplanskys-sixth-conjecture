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

public import LeanK6.Moduli.RootStacks.Ratios.ChartBase

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 55000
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

abbrev Roots (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) :=
  Comma (canonical m S) (power m r S)

def canonicalIso (m : ℕ) [Fact (2 ≤ m)] (S : Site) :
    forget m 1 S ⋙ canonical m S ≅ bundle m 1 S ⋙ 𝟭 (Bundle m S) :=
  Functor.isoWhiskerLeft (forget m 1 S) (presentedIso m S) ≪≫
    (Functor.associator (forget m 1 S) _ _).symm ≪≫
    Functor.isoWhiskerRight (chooseIso m S) (bundle m 1 S) ≪≫
    (bundle m 1 S).leftUnitor ≪≫ (bundle m 1 S).rightUnitor.symm

def rightIso (m r : ℕ) [NeZero r] (S : Site) :
    power m r S ⋙ 𝟭 (Bundle m S) ≅ 𝟭 (Bundle m S) ⋙ power m r S :=
  (power m r S).rightUnitor ≪≫ (power m r S).leftUnitor.symm

def sheafBase (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) : LineBundleRootData m r S ⥤ Roots m r S :=
  Comma.map (canonicalIso m S).hom (rightIso m r S).hom

instance sheafEquivalence : (sheafBase m r S).IsEquivalence :=
  Comma.isEquivalenceMap (canonicalIso m S).hom (rightIso m r S).hom

def classify (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) :
    (rootStack m r).space.fiber S.unop ≌ Roots m r S :=
  (classified m r S).trans (sheafBase m r S).asEquivalence

theorem classify_left (X : Section (roots m r) S) :
    ((classify m r S).functor.obj X).left.as = (underlying X).value :=
  ordinary_value X

theorem classify_right (X : Section (roots m r) S) :
    ((classify m r S).functor.obj X).right = (bundle m r S).obj X := rfl

theorem classify_scalar {X Y : Section (roots m r) S} (p : X ⟶ Y)
    (f : T ⟶ S) (h : X.domain f) (g : Y.domain f) (k : Index m) :
    scalar ((classify m r S).functor.map p).right f h g k = localScale (p.app f h g) k := rfl

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
