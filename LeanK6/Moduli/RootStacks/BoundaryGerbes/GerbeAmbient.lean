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

public import LeanK6.Moduli.RootStacks.BoundaryGerbes.GerbeAllPaths
public import LeanK6.Moduli.RootStacks.AnalyticComparison.ClutchResult

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 70000
set_option maxRecDepth 5200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 7600

namespace LeanK6.Divisibility.RootComparison.Etale
open CategoryTheory Opposite Bicategory Algebraic.Fibered
open scoped Classical CategoryTheory.Prod
variable {S T U V : Site}
open Algebraic RootAlgebra Clutching
open LeanK6.PeriodMaps.Spheres
namespace Gerbe
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

open SiteCover RootSpace Orbifold Moduli Moduli.Grafted
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
local notation "O" => complexPoint
local notation "hm" => (Fact.out : 2 ≤ m)

variable {t s n a : ℕ} [Fact (2 ≤ t)] [Fact (2 ≤ s)] [Fact (2 ≤ n)] (J : Join t s n a)
local notation "ht" => (Fact.out : 2 ≤ t)
local notation "hs" => (Fact.out : 2 ≤ s)
local notation "hn" => (Fact.out : 2 ≤ n)


open CategoryTheory.Functor

section
variable {A B C D E G H K : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* E] [Category* G] [Category* H] [Category* K]

def pullIso (F : A ⥤ B) (e : C ≌ B) : F ≅ (F ⋙ e.inverse) ⋙ e.functor :=
  isoWhiskerLeft F e.counitIso.symm

def pullBinary (U : A × B ⥤ K) (V : A ⥤ D) (W : B ⥤ E) (L : D × E ⥤ K)
    (F : C × G ⥤ H) (P : C ≌ D) (Q : G ≌ E) (R : H ≌ K)
    (h : U ≅ (V.prod W) ⋙ L) (k : F ⋙ R.functor ≅ (P.functor.prod Q.functor) ⋙ L) :
    U ≅ ((V ⋙ P.inverse).prod (W ⋙ Q.inverse)) ⋙ F ⋙ R.functor :=
  h ≪≫ isoWhiskerRight (NatIso.prod (pullIso V P) (pullIso W Q)) L ≪≫
    isoWhiskerLeft ((V ⋙ P.inverse).prod (W ⋙ Q.inverse)) k.symm

end

def toStack (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :=
  (rootProjection m r).induced ⋙ (toRoots m r).inverse

def toStackIso (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    (rootProjection m r).induced ≅ toStack m r ⋙ (toRoots m r).functor :=
  pullIso (rootProjection m r).induced (toRoots m r)

def ambientIso (r : ℕ) [NeZero r] :
    gerbe J ht hs r ⋙ (ambient J r).induced ≅
      ((toStack t r).prod (toStack s r)) ⋙ total J r ⋙ (toRoots n r).functor :=
  pullBinary (gerbe J ht hs r ⋙ (ambient J r).induced)
    (rootProjection t r).induced (rootProjection s r).induced (rootClutch J r).induced
    (Clutching.total J r) (toRoots t r) (toRoots s r) (toRoots n r)
    (projectionIso J r ≪≫ clutchIso J r) (Clutching.square J r)

end Gerbe

end LeanK6.Divisibility.RootComparison.Etale
end
