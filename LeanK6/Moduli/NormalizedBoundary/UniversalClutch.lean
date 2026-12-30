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

public import LeanK6.Moduli.NormalizedBoundary.UniversalCriterion
public import LeanK6.Moduli.NormalizedBoundary.PointLift

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open RootAlgebra RootAlgebra.Normalization Moduli
open scoped Classical

namespace Universal

open Pseudofunctor
open scoped Pseudofunctor.StrongTrans
variable {X : Base ⥤ᵖ Cat.{1,1}} {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]
variable {S T U V : Site}

open LeanK6.PeriodMaps.Spheres SiteCover
open scoped CategoryTheory.Prod

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)


abbrev source (t s r : ℕ) [Fact (2 ≤ t)] [Fact (2 ≤ s)] [NeZero r] : Base ⥤ᵖ Cat.{1,1} :=
  Diagram.product (roots t r).diagram (roots s r).diagram

abbrev joinMap (r : ℕ) [NeZero r] : source t s r ⟶ (roots n r).diagram :=
  Clutching.algebraic J r

theorem clutch_presents (r : ℕ) [NeZero r] :
    PresentsBranch (joinMap J r) (Sew.Band.seamCut J) where
  vanishes {S} z := Gerbe.vanishing J z.1 z.2
  covers i := by
    let W := Model.obj r i (Sew.Band.seamCut J)
    have h : Gerbe.OnDivisor J W := fun f a => Model.vanishing r i _ f a
    refine ⟨Gerbe.essential J W,(Gerbe.essential_iff J W).mpr h,?_⟩
    rintro T f ⟨x,y,u⟩
    exact ⟨(x,y),u⟩
  connected {S} x y u := by
    let v : (Gerbe.project J r S).obj (x.1,x.2) ⟶ (Gerbe.project J r S).obj (y.1,y.2) := u
    refine ⟨Gerbe.lifts J v,Gerbe.locally_full J v,?_⟩
    rintro T f ⟨p,q,_⟩
    exact ⟨p ×ₘ q⟩

theorem clutch_unique (r : ℕ) [NeZero r] :
    UniqueLift (joinMap J r) := (clutch_presents J r).unique

def clutchSystem (r : ℕ) [NeZero r] : System (joinMap J r) :=
  fixedSystem _ (Sew.Band.seamCut J) (clutch_presents J r).vanishes

def clutchLift (r : ℕ) [NeZero r] : source t s r ⟶ diagram n r :=
  (clutchSystem J r).lift

def clutchFactor (r : ℕ) [NeZero r] : clutchLift J r ≫ forget n r ≅ joinMap J r :=
  (clutchSystem J r).factor

theorem clutch_send (x : Ambient t r S) (y : Ambient s r S) :
    send (clutchLift J r) (S:=S) (x,y) = sew J x y := rfl

end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
