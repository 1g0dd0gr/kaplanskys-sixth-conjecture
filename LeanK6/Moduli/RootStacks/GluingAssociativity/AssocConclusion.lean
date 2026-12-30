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

public import LeanK6.Moduli.RootStacks.GluingAssociativity.AssocSpecialization

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 71000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
open Algebraic RootComparison.Etale RootComparison.Etale.Clutching
open RootComparison.Etale.Clutching.Framed RootComparison.Etale.Gerbe
open LeanK6.PeriodMaps.Spheres
variable {S T U V : Site}
variable {m t s n a r : ℕ} [NeZero r]
variable {ι : Type} {d : ι → ℕ} [∀ i, Fact (2 ≤ d i)] {P Q : Plan d n}

open SiteCover RootSpace Orbifold Moduli Moduli.Grafted
open Moduli.RootCurve
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
local notation "O" => complexPoint
variable [hn : Fact (2 ≤ n)]

open scoped Pseudofunctor.StrongTrans
open LeanK6.PeriodMaps.Sphere.Geo.Latitude

namespace Same
variable [Finite ι]

theorem comparison_label (e : P.Same Q) (x : ∀ i, Reading (d i) r) :
    ((P.total x).encode (Q.total x)
      (((e.modification r).hom.as.app (.mk (op O))).toNatTrans.app (points x))).val = 1 :=
  e.label_identity x

variable [Fact (2 ≤ t)] [Fact (2 ≤ s)] {J : Join t s n a} {A : Plan d t} {B : Plan d s}

theorem choice (e : P.Same (Plan.fork J A B)) (x : ∀ i, Reading (d i) r)
    (v : P.stack (points x) ⟶ (Plan.fork J A B).stack (points x))
    (h : fixedOutside J (inv (e.component (points x)) ≫ v)) :
    ∃ j : ℤ, ((P.total x).encode ((Plan.fork J A B).total x) v).val = geo r n a (a+s) ^ j := by
  obtain ⟨j,u⟩ := ambiguity_power J (A.total x) (B.total x) (P.total x)
    (e.component (points x)) v h
  exact ⟨j,u.trans ((congrArg (· * _) (e.label_identity x)).trans (one_mul _))⟩

end Same

end LeanK6.Divisibility.RootAlgebra.Sew.Refinement.Plan
end
