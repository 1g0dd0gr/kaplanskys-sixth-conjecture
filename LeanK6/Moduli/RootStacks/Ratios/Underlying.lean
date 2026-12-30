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

public import LeanK6.Moduli.RootStacks.Ratios.Sheaf
public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleEdges

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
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


def entries (x : Local m r S) : Data m S.unop :=
  Data.coordinates (RootComparison.Etale.read x).base

theorem entries_pull (x : Local m r S) (f : T ⟶ S) :
    entries (x.pull f) = (entries x).push f.unop.hom.toRingHom := by
  rw [entries,entries,read_pull,Slice.base_push,Data.coordinates_push]

variable [Fact (2 ≤ m)]

theorem entries_change {x y : Local m r S} (p : x ⟶ y) : (entries x).Rel (entries y) :=
  Data.common_iff.mp (show Slice.Arrow (read x) (read y) from p).base

def underlying (X : Section (roots m r) S) : Family m S where
  domain := X.domain
  cover := X.cover
  data f h := entries (X.obj f h)
  change f h g := by
    rw [← entries_pull]
    exact entries_change (X.change f h g)

theorem underlying_pull (X : Section (roots m r) S) (f : T ⟶ S) :
    underlying (X.restrict f) = (underlying X).restrict f := rfl

variable [NeZero r]

theorem underlying_change {X Y : Section (roots m r) S} (p : X ⟶ Y) :
    (underlying X).Rel (underlying Y) :=
  fun f h k => entries_change (p.app f h k)

def forget (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (S : Site) :
    Section (roots m r) S ⥤ Discrete (CrossRatios m S) where
  obj X := .mk (underlying X).value
  map p := eqToHom (congrArg Discrete.mk ((Family.eq_iff _ _).mpr (underlying_change p)))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem forget_pull (X : Section (roots m r) S) (f : T ⟶ S) :
    ((forget m r T).obj (X.restrict f)).as = pull f ((forget m r S).obj X).as := rfl

def restrictRatios (m : ℕ) (f : T ⟶ S) :
    Discrete (CrossRatios m S) ⥤ Discrete (CrossRatios m T) :=
  Discrete.functor fun x => Discrete.mk (pull f x)

def natural (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] (f : T ⟶ S) :
    Section.pull (roots m r) f ⋙ forget m r T ≅ forget m r S ⋙ restrictRatios m f :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => Subsingleton.elim _ _)

abbrev atlasPt {a : TreeIndex m} (x : Slice (tree a) r S.unop) : Local m r S :=
  Bundled.chartObj (S:=S) a x

omit [Fact (2 ≤ m)] [NeZero r] in
theorem entries_atlasPt {a : TreeIndex m} (x : Slice (tree a) r S.unop) :
    entries (atlasPt x) = Data.coordinates x.base := by rw [entries,atlasPt,Bundled.chartObj_read]

omit [NeZero r] in
theorem underlying_single (x : Local m r S) :
    (underlying (Section.single (A:=roots m r) x)).value = global (entries x) := by
  apply (Family.eq_iff _ _).mpr
  intro T f _ _
  change (entries (x.pull f)).Rel ((entries x).push f.unop.hom.toRingHom)
  rw [entries_pull]

end LeanK6.Divisibility.RootAlgebra.Ratios
end
