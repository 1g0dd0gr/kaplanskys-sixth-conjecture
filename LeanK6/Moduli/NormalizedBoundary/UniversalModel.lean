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

public import LeanK6.Moduli.NormalizedBoundary.UniversalBranch
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 165000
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

theorem flat_cancel {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.Flat) {a : A} (ha : a ∈ nonZeroDivisors A) (b : B)
    (h : b * f a = 0) : b = 0 := by
  let := f.toAlgebra
  let : Module.Flat A B := hf
  have r : IsSMulRegular B a := Module.Flat.isSMulRegular_of_nonZeroDivisors ha
  apply r
  change a • b = a • (0 : B)
  rw [smul_zero,Algebra.smul_def,mul_comm]
  exact h

theorem fixed_of_zero {ι A : Type} [Fintype ι] [CommRing A] (e : Components ι A) (i : ι)
    (h : ∀ j, i ≠ j → e.val j = 0) : e = Components.oneAt A i := by
  apply (Components.oneAt_iff e i).mpr
  have a := e.total
  rw [Finset.sum_eq_single i (fun j _ hj => h j (Ne.symm hj)) (by simp)] at a
  exact a

namespace Model
variable (r : ℕ) (i : TreeIndex m) (D : Cut m)

abbrev Ring := Slice.Ring (tree i) r ⧸ Slice.seamIdeal (tree i) r D

def quotient : (charts m r i).unop →+* Ring r i D :=
  Ideal.Quotient.mk (Slice.seamIdeal (tree i) r D)

def base : Site := RelativeSpec.obj (S:=charts m r i) (B:=Ring r i D) (quotient r i D)

def projection : base r i D ⟶ charts m r i := by
  let g := RelativeSpec.projection (S:=charts m r i) (B:=Ring r i D) (quotient r i D)
  exact g

def chart : Local m r (base r i D) := ⟨i,projection r i D⟩

def obj : Ambient m r (base r i D) := Section.single (A:=roots m r) (chart r i D)

variable [NeZero r]

theorem vanishing : Vanishes D (obj r i D) := by
  let P : Presentation (obj r i D) := ⟨chart r i D,𝟙 _⟩
  rw [chart_iff P D]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Slice.cut_zero (tree i) r D)

omit [NeZero r] in
theorem forced (f : T ⟶ base r i D) (hf : f.unop.hom.toRingHom.Flat)
    (e : Fiber ((obj r i D).restrict f)) : e.val = Components.oneAt T.unop D := by
  refine fixed_of_zero e.val D fun E hE => flat_cancel f.unop.hom.toRingHom hf
    (Slice.seam_separate (tree i) r D E hE) _ ?_
  have h := (Equations.single ((chart r i D).pull f) (e:=e.val)).mp e.property E
  rw [read_pull,Slice.section_push,read,Slice.section_push] at h
  exact h

variable {r : ℕ} [NeZero r] {D : Cut m} {W : Ambient m r S}

theorem factor (P : Presentation W) (h : Vanishes D W) :
    ∃ f : S ⟶ base r P.chart.index D, Nonempty ((obj r P.chart.index D).restrict f ⟶ W) := by
  have k := (chart_iff P D).mp h
  let I := Slice.seamIdeal (tree P.chart.index) r D
  let u := P.chart.point.unop.hom.toRingHom
  have v : I ≤ RingHom.ker u := (Ideal.span_singleton_le_iff_mem _).mpr k
  let q := Ideal.Quotient.lift I u v
  let f := RelativeSpec.lift (S:=charts m r P.chart.index) (B:=Ring r P.chart.index D)
    (quotient r P.chart.index D) P.chart.point q rfl
  have a : (chart r P.chart.index D).pull f.val = P.chart := by
    change (⟨P.chart.index,f.val ≫ projection r P.chart.index D⟩ :
      Local m r S) = P.chart
    exact congrArg (fun t => (⟨P.chart.index,t⟩ : Local m r S)) f.property
  refine ⟨f.val,⟨?_⟩⟩
  change Section.single (A:=roots m r) ((chart r P.chart.index D).pull f.val) ⟶ W
  rw [a]
  exact P.arrow

end Model
end Universal

end LeanK6.Divisibility.RootComparison.Etale.NormalizedBoundary
end
