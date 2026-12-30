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

public import LeanK6.Moduli.Relabeling.BranchAction

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.LabelAction
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open LeanK6.Divisibility Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open scoped Classical CategoryTheory.Prod
open Moduli
variable {S T U V : Site}
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open NormalizedBoundary
variable {D E : Cut m}
variable {W W' : Section (roots m r) S}

namespace Action
variable (F : Action m r)
variable (h : ∀ {T : Site} (X : Section (roots m r) T), Fixed D X ↔ Fixed E ((F.lift T).obj X))
include h

def onBranch (S : Site) : Branch D r S ⥤ Branch E r S where
  obj Y := ⟨(F.lift S).obj Y.obj,(h Y.obj).mp Y.onBoundary⟩
  map u := (F.lift S).map u
  map_id X := (F.lift S).map_id X.obj
  map_comp p q := (F.lift S).map_comp p q

variable [hF : ∀ Z : Site, (F.lift Z).IsEquivalence]

def fullBranch (S : Site) : (F.onBranch h S).FullyFaithful where
  preimage {X Y} p := (F.lift S).preimage (X:=X.obj) (Y:=Y.obj) p
  map_preimage {X Y} p := (F.lift S).map_preimage (X:=X.obj) (Y:=Y.obj) p
  preimage_map {X Y} p := (F.lift S).preimage_map (X:=X.obj) (Y:=Y.obj) p

instance onBranch_equivalence (S : Site) : (F.onBranch h S).IsEquivalence where
  full := (F.fullBranch h S).full
  faithful := (F.fullBranch h S).faithful
  essSurj := ⟨fun Y => by
    let X := (F.lift S).objPreimage Y.obj
    let i : (F.lift S).obj X ≅ Y.obj := (F.lift S).objObjPreimageIso Y.obj
    let Z : Branch D r S := ⟨X,(h X).mpr (fixed_map i.inv Y.onBoundary)⟩
    exact ⟨Z,⟨asIso (show (F.onBranch h S).obj Z ⟶ Y from i.hom)⟩⟩⟩

def branchEquivalence (S : Site) : Branch D r S ≌ Branch E r S :=
  (F.onBranch h S).asEquivalence

end Action

end LeanK6.Divisibility.RootAlgebra.LabelAction
end
