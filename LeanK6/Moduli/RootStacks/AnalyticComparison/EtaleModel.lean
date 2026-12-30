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

public import LeanK6.Moduli.RootStacks.AnalyticComparison.EtaleRoot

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

open RootAlgebra Algebraic SiteCover
variable {m r : ℕ} [Fact (2 ≤ m)] [NeZero r]

abbrev base (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] := (rootStack m r).space

def generic (r : ℕ) [NeZero r] (i : TreeIndex m) : (base m r).fiber (chart (tree i) r).Coord :=
  Section.single (A:=roots m r) ⟨i,𝟙 _⟩

def universal (r : ℕ) [NeZero r] (i : TreeIndex m) :
    Algebraic.Fibered.Family (base m r) (chart (tree i) r) :=
  RepresentableFamilies.family (rootStack m r).coherent (generic r i)

def coordinate (i : TreeIndex m) {K : Type} [CommRing K] [Algebra ℂ K]
    (x : (chart (tree i) r).Pt K) : Local m r (op (CommAlgCat.of ℂ K)) :=
  ⟨i,(CommAlgCat.ofHom (Affine.evaluate x)).op⟩

variable {K L : Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]

theorem universal_obj (i : TreeIndex m) (x : (chart (tree i) r).Pt K) :
    (universal r i).obj x = Section.single (A:=roots m r) (coordinate i x) := rfl

omit [Fact (2 ≤ m)] [NeZero r] in
theorem read_coordinate (i : TreeIndex m) (x : (chart (tree i) r).Pt K) :
    read (coordinate i x) = RootAlgebra.chartPoints (tree i) r K x := by
  change RootAlgebra.chartPoints (tree i) r K
    (Affine.push (Affine.evaluate x) (chart (tree i) r).universal) = _
  rw [Affine.push_evaluate]

def evaluate : (base m r).fiber ℂ ⥤ Local m r complexPoint :=
  (onPoints m r).inverse

theorem evaluate_universal (i : TreeIndex m) (x : (chart (tree i) r).C) :
    evaluate.obj ((universal r i).obj x) = coordinate i x := rfl

def curve (x : (base m r).fiber ℂ) : Moduli.RootCurve m r :=
  (read (evaluate.obj x)).frame.curve

theorem curve_universal (i : TreeIndex m) (x : (chart (tree i) r).C) :
    curve ((universal r i).obj x) = interpret (tree i) r x := by
  rw [curve,evaluate_universal,read_coordinate]
  rfl

def chartObject (x : FiniteNormal m r) : (base m r).fiber ℂ := (universal r x.1).obj x.2

def analyticBase (m r : ℕ) [Fact (2 ≤ m)] [NeZero r] :
    C(FiniteNormal m r,Moduli.RootCurve m r) :=
  ⟨fun x => curve (chartObject x),(finiteBase m r).continuous.congr
    (fun x => (curve_universal x.1 x.2).symm)⟩

theorem analytic_eq : analyticBase m r = finiteBase m r :=
  ContinuousMap.ext fun x => curve_universal x.1 x.2

end LeanK6.Divisibility.RootComparison.Etale
end
