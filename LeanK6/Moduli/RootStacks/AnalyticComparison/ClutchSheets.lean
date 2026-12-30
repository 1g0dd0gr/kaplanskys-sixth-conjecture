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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchReadScale
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchBranch
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchPaired

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical

variable {S T U V : Site}

open Algebraic RootAlgebra

namespace Clutching
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open LeanK6.PeriodMaps.Spheres
variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)]
  (J : Join t s n a)

open Bundled SiteCover
open scoped CategoryTheory.Prod

abbrev charted (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :=
  ((dm m r).rep ()).chart

abbrev sheets (r : ℕ) [NeZero r] :
    Algebraic.Fibered.Cover (atlasFamily n r) (inputs J r)
      ((Bundled.presentation t r).dim + (Bundled.presentation s r).dim) :=
  (Stack.model (algebraic J r) () ()).cover

abbrev axes (t s r : ℕ) [Fact (2 ≤ t)] [Fact (2 ≤ s)] [NeZero r] :=
  (Bundled.presentation t r).Obj × (Bundled.presentation s r).Obj

abbrev points (x : axes t s r) := Morphism.base
  (Bundled.presentation t r) (Bundled.presentation s r) x

abbrev target (r : ℕ) [NeZero r] :=
  Composite.paired (projected t r) (projected s r) (Sew.family J r)

variable {i j x y : axes t s r} (h : x ∈ (localModel J r).U i)
  (k : y ∈ (localModel J r).U j)

abbrev branch (h : x ∈ (localModel J r).U i) :=
  (localModel J r).sectionAt i ⟨x,h⟩

abbrev landing (h : x ∈ (localModel J r).U i) :=
  (sheets J r).z.map (branch J h)

def onBranch (h : x ∈ (localModel J r).U i) : Isom J (points x) (landing J h) :=
  Branch.identify (pairMap J r) (charted t r) (charted s r) (charted n r) (sheets J r) h

theorem branch_natural (f : x ⟶ y) :
    (evaluation n r).map ((localModel J r).arrow h k f) ≫ onBranch J k =
      onBranch J h ≫ (rule J r).outputPoints.map
        ((evaluation t r).map f.1 ×ₘ (evaluation s r).map f.2) :=
  Branch.natural (pairMap J r) (charted t r) (charted s r) (charted n r)
    (sheets J r) h k f

theorem matched {u v : (domain t s r).C} {w : (Bundle.objects n r).C} (e : u = v)
    (p : Isom J u w) :
    pack (readMatch J p) =
      pack (readMatch J (x:=v) (z:=w) (p ≫ eqToHom (congrArg (inputs J r).obj e))) := by
  subst v
  rw [eqToHom_refl,Category.comp_id]

theorem match_continuous (i : axes t s r) :
    Continuous fun x : (localModel J r).U i => pack (readMatch J (onBranch J x.property)) :=
  ((readMatch_continuous J (sheets J r).iso).comp ((localModel J r).sectionAt i).continuous).congr
    (fun x => matched J ((localModel J r).section_eq x.property)
      ((sheets J r).iso.app (branch J x.property)))

abbrev localMatch (h : x ∈ (localModel J r).U i) := readMatch J (onBranch J h)

theorem local_natural (f : x ⟶ y) :
    (projection n r).map ((localModel J r).arrow h k f) ≫ localMatch J k =
      localMatch J h ≫ (target J r).base.map f :=
  readMatch_natural J (x:=points x) (x':=points y) (z:=landing J h) (z':=landing J k)
    (onBranch J h) (onBranch J k)
    ((evaluation t r).map f.1 ×ₘ (evaluation s r).map f.2)
    ((evaluation n r).map ((localModel J r).arrow h k f))
    (branch_natural J h k f)

def chartComparison (r : ℕ) [NeZero r] :
    Comparison (localModel J r).localMap (projected n r) (target J r) where
  app {i x} h := localMatch J (i:=i) (x:=x) h
  natural {i j x y} h k f := local_natural J (i:=i) (j:=j) (x:=x) (y:=y) h k f
  continuous i := match_continuous J i

end Clutching

end LeanK6.Divisibility.RootComparison.Etale
end
