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

public import LeanK6.Moduli.UniversalCurve.Contractions.ContractionPatch

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8400
set_option maxRecDepth 4700

namespace LeanK6.Divisibility.RootAlgebra.Ratios
open Algebraic
open scoped Classical
open Moduli Moduli.Tree
open CategoryTheory Opposite Algebraic.Fibered

namespace Contraction

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {m : ℕ}

namespace Patch

structure Restriction (P : Patch m R) (Q : Patch m S)
    (f : R →+* S) (a : P.Needle) (b : Q.Needle) where
  L : Type
  M : Type
  N : Type
  [ringL : CommRing L]
  [ringM : CommRing M]
  [ringN : CommRing N]
  near : Q.U →+* L
  away : Q.U →+* M
  left : L →+* N
  right : M →+* N
  universal : ∀ x y, left x = right y → ∃ z, near z = x ∧ away z = y
  oldU : P.U →+* L
  oldV : P.V →+* M
  oldW : P.W →+* N
  oldLeft : ∀ x, left (oldU x) = oldW (P.l x)
  oldRight : ∀ y, right (oldV y) = oldW (P.r y)
  square : ∀ x, left (near x) = right (away x)
  scale : Lˣ
  parameter : near b.t = scale.val * oldU a.t
  regular : IsUnit (away b.t)
  sectionMap : L →+* S
  pole : ∀ x, sectionMap (oldU x) = f (a.sectionMap x)
  centered : ∀ x, sectionMap (near x) = b.sectionMap x
  normalized : sectionMap scale.val = 1
  outside : P.V →+* Q.V
  common : M →+* Q.W
  commonNear : ∀ x, common (away x) = Q.l x
  commonAway : ∀ y, common (oldV y) = Q.r (outside y)
  marked : ∀ i y, Q.marks i (outside y) = f (P.marks i y)

attribute [instance] Restriction.ringL Restriction.ringM Restriction.ringN

variable {P : Patch m R} {Q : Patch m S} {f : R →+* S}
  {a : P.Needle} {b : Q.Needle}

namespace Restriction

variable (F : Restriction P Q f a b)

def compatible : Prop :=
  match Q.point, P.point with
  | .inl j, .inl i => ∃ h : F.L →+* S,
      (∀ x, h (F.near x) = j x) ∧ ∀ x, h (F.oldU x) = f (i x)
  | .inl j, .inr i => ∃ h : F.M →+* S,
      (∀ x, h (F.away x) = j x) ∧ ∀ y, h (F.oldV y) = f (i y)
  | .inr j, .inl i => ∃ h : P.W →+* S,
      (∀ y, h (P.r y) = j (F.outside y)) ∧ ∀ x, h (P.l x) = f (i x)
  | .inr j, .inr i => ∀ y, j (F.outside y) = f (i y)

include F in
theorem extend (x : P.FunctionPair) (ha : x.toPole = a) :
    ∃ y : Q.FunctionPair, y.toPole = b ∧ y.z = F.outside x.z ∧
      F.near y.n = F.scale.val * F.oldU x.n ∧
      F.away y.n = F.away b.t * F.oldV x.z := by
  have ht : x.t = a.t := congrArg Pole.t ha
  have hs : a.sectionMap x.n = 1 := by rw [← ha]; exact x.residue
  have e : F.left (F.scale.val * F.oldU x.n) = F.right (F.away b.t * F.oldV x.z) := by
    rw [map_mul,map_mul,F.oldLeft,F.oldRight,← F.square,F.parameter,
      map_mul,F.oldLeft,x.glue,ht,map_mul,mul_assoc]
  obtain ⟨n,hn,gn⟩ := F.universal _ _ e
  have sn : b.sectionMap n = 1 := by
    rw [← F.centered,hn,map_mul,F.normalized,one_mul,F.pole,hs,map_one]
  have ln : Q.l n = Q.l b.t * Q.r (F.outside x.z) := by
    rw [← F.commonNear,gn,map_mul,F.commonNear,F.commonAway]
  exact ⟨⟨b,n,F.outside x.z,sn,ln⟩,rfl,rfl,hn,gn⟩

end Restriction

end Patch

end Contraction

end LeanK6.Divisibility.RootAlgebra.Ratios
end
