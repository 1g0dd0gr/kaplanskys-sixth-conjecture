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

public import LeanK6.Moduli.UniversalCurve.Deformations.VariationTest
public import LeanK6.Moduli.UniversalCurve.Deformations.VelocityVanish

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 4600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 6600

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open scoped Classical

open Algebraic
open Moduli Moduli.Tree CategoryTheory CategoryTheory.Limits Opposite Algebraic.Fibered

namespace Models
open Universal AlgebraicGeometry


open ProjectiveLine RootComparison.Etale

namespace Variation

variable {S T X Y Z W : Site} {A B : SchemeOver} {p : A ⟶ space X}
variable {F G : A ⟶ line S} {u : space Y ⟶ A} {b : Bool} {x y : Y.unop}

open FamilyOf
variable {m : ℕ} {hm : 2 ≤ m} {d : Data m X.unop} {D : Distance m}
variable {F G : curve (X:=X) hm d ⟶ line S}

variable [IsLocalRing X.unop] {K : Type} [Field K] [Algebra ℂ K] [IsAlgClosed K]
variable (k : Test hm d D F G) (q : Direction (π hm d) F G)
  (v : spec K ⟶ X) (h : ∀ z ∈ IsLocalRing.maximalIdeal X.unop, v.unop.hom z = 0)

local instance : Flat (π (X:=X) hm d).left := FamilyOf.flat hm d

namespace Test

omit [IsAlgClosed K] in
include h in
theorem above_change (t : space T ⟶ curve hm (imageOf d v)) :
    Above (π hm d) (t ≫ baseChange hm d v) := by
  have e : toBase (π hm d) (t ≫ baseChange hm d v) =
      toBase (π hm (imageOf d v)) t ≫ v := by
    apply send_injective
    rw [send_comp,toBase_eq,toBase_eq,Category.assoc,baseChange_base,Category.assoc]
  intro a ha
  rw [e]
  exact (congrArg (toBase (π hm (imageOf d v)) t).unop.hom (h a ha)).trans (map_zero _)

omit [IsAlgClosed K] [IsLocalRing X.unop] in
include k in
theorem has_point (f : T ⟶ spec K) (t : space T ⟶ curve hm (imageOf d v)) (b : Bool)
    (z : T.unop) (e : t ≫ projectTo hm (imageOf d v) D.ne = (ofPair f (Universal.parameter b z)).val) :
    Has F (t ≫ baseChange hm d v) b z :=
  (k.axis _ _ _).mpr ((has_change hm d D v t b z).mp ⟨f,e⟩)

omit [IsAlgClosed K] in
theorem congr_rate {u t : space T ⟶ curve hm d} {b : Bool} {z : T.unop}
    {i : Above (π hm d) u} {j : Above (π hm d) t} {a : Has F u b z}
    {c : Has F t b z} (e : u = t) :
    q.rate k.parallel i a = q.rate k.parallel j c := by
  subst u
  rfl

def velocity : Velocity (projectTo (X:=spec K) hm (imageOf d v) D.ne) where
  value f t b z e := q.rate k.parallel (above_change v h t) (k.has_point v f t b z e)
  natural f t b z e g s := by
    have l := q.rate_pull k.parallel (above_change v h t) (k.has_point v f t b z e) g
      ((above_change v h t).restrict g) ((k.has_point v f t b z e).restrict g)
    exact (k.congr_rate q (Category.assoc _ _ _)).trans l
  reciprocal u x y _ hx hy :=
    q.reciprocal k.parallel (above_change v h _) _ _ (k.has_point v _ _ _ _ hx)
      (k.has_point v _ _ _ _ hy) (k.geometric K _)

end Test

end Variation

end Models

end LeanK6.Divisibility.RootAlgebra.Ratios
end
