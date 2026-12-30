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

public import LeanK6.Moduli.RootStacks.Ratios.LineTable
public import LeanK6.Moduli.RootStacks.Ratios.RatioLaw
public import LeanK6.Moduli.RootStacks.Ratios.LineUnroot

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 38000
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

variable (X : Family m S)

def chartData (f : T ⟶ S) (h : X.adapted f) : Data m T.unop := X.data f h.choose

def chartTree (f : T ⟶ S) (h : X.adapted f) := tree h.choose_spec.choose

def parameter (f : T ⟶ S) (h : X.adapted f) (k : Index m) :=
  Data.coefficient (d:=chartData X f h) (T:=chartTree X f h)
    ((Data.fits (read (Ordinary.localChart X f h)).base).transfer (Ordinary.represents X f h)) k

theorem parameter_agree (f : T ⟶ S) (h : X.adapted f) (k : Index m) :
    parameter X f h k = (read (Ordinary.localChart X f h)).sectionVal k :=
  (Data.coefficient_eq (q:=(read (Ordinary.localChart X f h)).base)
    (Ordinary.represents X f h) k).trans (Ordinary.sectionVal _ _)

variable [Fact (2 ≤ m)]

def factor (f : T ⟶ S) (h : X.adapted f) (g : U ⟶ T) (k : Index m) :=
  let h' := X.adapted.downward_closed h g
  let x := Ordinary.localChart X f h
  let y := Ordinary.localChart X (g ≫ f) h'
  let p : x.pull g ⟶ y := (Ordinary.sectionOf X).change f h g
  Data.transition
    ((Data.fits (read (x.pull g)).base).transfer
      ((entries_change p).trans (Ordinary.represents X (g ≫ f) h')))
    ((Data.fits (read y).base).transfer (Ordinary.represents X (g ≫ f) h'))
    (Data.frames Fact.out (q:=(read (x.pull g)).base)
      ((entries_change p).trans (Ordinary.represents X (g ≫ f) h')))
    (Data.frames Fact.out (q:=(read y).base) (Ordinary.represents X (g ≫ f) h')) k

theorem factor_agree (f : T ⟶ S) (h : X.adapted f) (g : U ⟶ T) (k : Index m) :
    factor X f h g k = (localScale ((Ordinary.sectionOf X).change f h g) k : U.unop) := by
  let x := Ordinary.localChart X f h
  let y := Ordinary.localChart X (g ≫ f) (X.adapted.downward_closed h g)
  let p : x.pull g ⟶ y := (Ordinary.sectionOf X).change f h g
  let b := (show Slice.Arrow (read (x.pull g)) (read y) from p).base
  have e := (entries_change p).trans (Ordinary.represents X _ _)
  exact (Data.transition_eq Fact.out b e k).trans
    (congrArg Units.val (linear (x:=read (x.pull g)) (y:=read y) p rfl rfl b k)).symm

theorem unit_factor (f : T ⟶ S) (h : X.adapted f) (g : U ⟶ T) (k : Index m) :
    IsUnit (factor X f h g k) := by
  rw [factor_agree]
  exact Units.isUnit _

def directTable : Table m X.adapted where
  value := parameter X
  transition f h g k := (unit_factor X f h g k).unit

theorem table_eq : directTable X = (system m 1).tabulate (Ordinary.sectionOf X) :=
  Table.ext (fun f h => parameter_agree X f h)
    (fun f h g k => Units.ext (factor_agree X f h g k))

theorem table_valid : (directTable X).Valid := by
  rw [table_eq]
  exact Rule.valid _ _

def fromFamily : Bundle m S := (directTable X).build (table_valid X) X.adapted_cover

omit [Fact (2 ≤ m)] in
theorem Table.build_eq {P : Sieve S} {a b : Table m P} (h : a = b)
    (ha : a.Valid) (hb : b.Valid) (c : P ∈ etaleTopology S) :
    a.build ha c = b.build hb c := by cases h; rfl

theorem fromFamily_eq : fromFamily X = (bundle m 1 S).obj (Ordinary.sectionOf X) :=
  Table.build_eq (table_eq X) (table_valid X) (Rule.valid _ _) X.adapted_cover

end Line

end LeanK6.Divisibility.RootAlgebra.Ratios
end
