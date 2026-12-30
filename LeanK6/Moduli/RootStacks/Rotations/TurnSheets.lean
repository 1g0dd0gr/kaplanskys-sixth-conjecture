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

public import LeanK6.Moduli.RootStacks.Rotations.TurnMatchContinuous

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Turning
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open LeanK6.PeriodMaps.Spheres
open Finset Topology Filter
open Refinement


open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed
open scoped Pseudofunctor.StrongTrans

variable {S T U V : Site} {r : ℕ} [NeZero r]
local notation "h₃" => (by decide : 2 ≤ 3)
local instance : Fact (2 ≤ 3) := ⟨h₃⟩

open RootComparison RootComparison.Etale.Bundled SiteCover
open scoped CategoryTheory.Prod

abbrev atlas3 (r : ℕ) [NeZero r] := charted 3 r

abbrev covering (r : ℕ) [NeZero r] :
    Algebraic.Fibered.Cover (atlasFamily 3 r) (input r)
      ((Bundled.presentation 3 r).dim + (Bundled.presentation 3 r).dim) :=
  (Stack.model (pair r) () ()).cover

abbrev target (r : ℕ) [NeZero r] :=
  Composite.paired (projected 3 r) (projected 3 r) (family r)

variable {i j x y : axes 3 3 r} (h : x ∈ (localPair r).U i)
  (k : y ∈ (localPair r).U j)

abbrev landing (h : x ∈ (localPair r).U i) :=
  (covering r).z.map ((localPair r).sectionAt i ⟨x,h⟩)

def onBranch (h : x ∈ (localPair r).U i) : Matching (points x) (landing h) :=
  Branch.identify (binary r) (atlas3 r) (atlas3 r) (atlas3 r) (covering r) h

theorem branch_natural (f : x ⟶ y) :
    (evaluation 3 r).map ((localPair r).arrow h k f) ≫ onBranch k =
      onBranch h ≫ (rule r).outputPoints.map
        ((evaluation 3 r).map f.1 ×ₘ (evaluation 3 r).map f.2) :=
  Branch.natural (binary r) (atlas3 r) (atlas3 r) (atlas3 r) (covering r) h k f

theorem match_eq {u v : (domain3 r).C} {w : (Bundle.objects 3 r).C} (e : u = v)
    (p : Matching u w) :
    pack (matchArrow p) =
      pack (matchArrow (x:=v) (z:=w) (p ≫ eqToHom (congrArg (input r).obj e))) := by
  subst v
  rw [eqToHom_refl,Category.comp_id]

theorem match_continuous (i : axes 3 3 r) :
    Continuous fun x : (localPair r).U i => pack (matchArrow (onBranch x.property)) :=
  ((matchArrow_continuous (covering r).iso).comp ((localPair r).sectionAt i).continuous).congr
    (fun x => match_eq ((localPair r).section_eq x.property)
      ((covering r).iso.app ((localPair r).sectionAt i x)))

abbrev localMatch (h : x ∈ (localPair r).U i) := matchArrow (onBranch h)

theorem local_natural (f : x ⟶ y) :
    (Clutching.projection 3 r).map ((localPair r).arrow h k f) ≫ localMatch k =
      localMatch h ≫ (target r).base.map f :=
  match_natural (x:=points x) (y:=points y) (z:=landing h) (w:=landing k)
    (onBranch h) (onBranch k) ((evaluation 3 r).map f.1 ×ₘ (evaluation 3 r).map f.2)
    ((evaluation 3 r).map ((localPair r).arrow h k f)) (branch_natural h k f)

def chartComparison (r : ℕ) [NeZero r] :
    Comparison (localPair r).localMap (projected 3 r) (target r) where
  app {i x} h := localMatch (i:=i) (x:=x) h
  natural {i j x y} h k f := local_natural (i:=i) (j:=j) (x:=x) (y:=y) h k f
  continuous i := match_continuous i

end LeanK6.Divisibility.RootAlgebra.Sew.Turning
end
