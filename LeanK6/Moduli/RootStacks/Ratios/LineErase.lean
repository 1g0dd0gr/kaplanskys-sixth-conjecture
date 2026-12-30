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

public import LeanK6.Moduli.RootStacks.Ratios.LineUnroot

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000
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

def plain (x : Local m r S) : Local m 1 S := plainPt (read x)

theorem plain_entries (x : Local m r S) : entries (plain x) = entries x := by
  rw [plain,plainPt,entries_atlasPt,Slice.unroot_base]
  rfl

theorem plain_coord [NeZero r] (x : Local m r S) (k : Index m) :
    (read (plain x)).sectionVal k = (read x).sectionVal k ^ r :=
  plainPt_coord (read x) k

variable [Fact (2 ≤ m)]

theorem plain_power {x : Local m r S} (f : T ⟶ S) {y : Local m r T} (p : x.pull f ⟶ y)
    (q : (plain x).pull f ⟶ plain y) (k : Index m) :
    localScale q k = localScale p k ^ r :=
  plainPt_power (x:=read x) f (y:=read y) p q k

def ofCharts {P : Sieve S} (hp : P ∈ etaleTopology S)
    (p : ∀ {T : Site} (f : T ⟶ S), P f → Local m 1 T)
    (e : ∀ {T U : Site} (f : T ⟶ S) (h : P f) (g : U ⟶ T),
      (entries ((p f h).pull g)).Rel (entries (p (g ≫ f) (P.downward_closed h g)))) :
    Section (roots m 1) S where
  domain := P
  cover := hp
  obj := p
  change f h g := Ordinary.arrow (e f h g)
  self _ _ := Ordinary.local_unique _ _
  cocycle _ _ _ _ := Ordinary.local_unique _ _

def ordinary (X : Section (roots m r) S) : Section (roots m 1) S :=
  ofCharts X.cover (fun f h => plain (X.obj f h)) (by
    intro T U f h g
    rw [entries_pull,plain_entries,plain_entries,← entries_pull]
    exact entries_change (X.change f h g))

theorem ordinary_value (X : Section (roots m r) S) :
    (underlying (ordinary X)).value = (underlying X).value := by
  apply (Family.eq_iff _ _).mpr
  intro T f h _
  change (entries (plain (X.obj f h))).Rel (entries (X.obj f h))
  rw [plain_entries]

variable [NeZero r]

def erase (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) :
    Section (roots m r) S ⥤ Section (roots m 1) S where
  obj := ordinary
  map {X Y} p := Ordinary.descend ((Family.eq_iff _ _).mp
    ((ordinary_value X).trans (((Family.eq_iff _ _).mpr (underlying_change p)).trans
      (ordinary_value Y).symm)))
  map_id _ := Ordinary.thin _ _
  map_comp _ _ := Ordinary.thin _ _

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
