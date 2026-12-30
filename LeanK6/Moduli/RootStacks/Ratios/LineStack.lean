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

public import LeanK6.Moduli.RootStacks.Ratios.LineIso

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

namespace LineBundleRootData
variable (Z : LineBundleRootData m r S)

theorem commutes : (bundle m 1 S).map (toBase Z) ≫ Z.hom =
    identify (recover Z) ≫ (power m r S).map (toLine Z) := by
  apply scalar_ext
  intro T f h g k
  have t : normalized Z f := h
  refine (scalar_comp ((bundle m 1 S).map (toBase Z)) Z.hom f h t.choose.1 g k).trans ?_
  refine Eq.trans ?_ (scalar_comp (identify (recover Z)) ((power m r S).map (toLine Z))
    f h t g k).symm
  rw [bundle_scalar,toBase_scale]
  exact ((iso Z f t).linear k).symm

def isoOfSquare {X Y : LineBundleRootData m r S} (l : X.left ⟶ Y.left) (p : X.right ⟶ Y.right)
    (h : (bundle m 1 S).map l ≫ Y.hom = X.hom ≫ (power m r S).map p) : X ≅ Y :=
  Comma.isoMk (asIso l) (asIso p) h

def comparison : (interpret m r S).obj (recover Z) ≅ Z :=
  isoOfSquare (toBase Z) (toLine Z) (commutes Z)

end LineBundleRootData

instance equivalence : (interpret m r S).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h => faithful h⟩
  full := ⟨fun {_ _} p => full p⟩
  essSurj := ⟨fun Z => ⟨LineBundleRootData.recover Z,⟨LineBundleRootData.comparison Z⟩⟩⟩

def classified (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) :
    (rootStack m r).space.fiber S.unop ≌ LineBundleRootData m r S := (interpret m r S).asEquivalence

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
