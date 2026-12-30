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

public import LeanK6.Moduli.RootStacks.Ratios.BaseLift

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 43000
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

def restrictData (Z : Roots m r S) (f : T ⟶ S) : Roots m r T where
  left := (restrictRatios m f).obj Z.left
  right := Z.right.restrict f
  hom := (comparisonRes Z.left f).hom ≫ Z.hom.restrict f

variable {W Z : Roots m r S}

theorem pull_comm (p : W ⟶ Z) (f : T ⟶ S) :
    ((canonical m S).map p.left).restrict f ≫ Z.hom.restrict f =
      W.hom.restrict f ≫ (power m r T).map (p.right.restrict f) :=
  ((Section.pull (atlas m) f).map_comp _ _).symm.trans
    ((congrArg ((Section.pull (atlas m) f).map) p.w).trans
      ((Section.pull (atlas m) f).map_comp _ _))

def restrictHom (p : W ⟶ Z) (f : T ⟶ S) : restrictData W f ⟶ restrictData Z f where
  left := (restrictRatios m f).map p.left
  right := p.right.restrict f
  w := by
    dsimp only [restrictData]
    rw [← Category.assoc,compare_natural,Category.assoc,pull_comm,Category.assoc]

def restrictRoots (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (f : T ⟶ S) :
    Roots m r S ⥤ Roots m r T where
  obj Z := restrictData Z f
  map p := restrictHom p f
  map_id _ := CommaMorphism.ext (Subsingleton.elim _ _) rfl
  map_comp p q := CommaMorphism.ext (Subsingleton.elim _ _)
    (p.right.restrict_comp q.right f)

theorem root_ext {p q : W ⟶ Z} (e : p.right = q.right) : p = q :=
  CommaMorphism.ext (Subsingleton.elim _ _) e

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
