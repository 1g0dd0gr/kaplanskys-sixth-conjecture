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

public import LeanK6.Moduli.RootStacks.Equations.Formula

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical
open Moduli Moduli.Tree
variable {m r : ℕ} {T : Tree m}
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

variable {t : Test T} {U V : Tree m}

def InChart (t : Test T) (U : Tree m) : Prop :=
  ∀ q : Coarse T ℂ, t.Open q → q.curve ∈ U.locus

theorem inChart_self (t : Test T) : InChart t T := fun q _ => q.curve_mem

theorem inChart_overlap (T U : Tree m) : InChart (overlap T U) U :=
  fun _ h => overlap_complex.mp h

theorem inChart_left (T U V : Tree m) : InChart (overlap T U * overlap T V) U :=
  fun _ h => overlap_complex.mp (Test.open_mul.mp h).1

theorem inChart_right (T U V : Tree m) : InChart (overlap T U * overlap T V) V :=
  fun _ h => overlap_complex.mp (Test.open_mul.mp h).2

structure Plot (t : Test T) (U : Tree m) where
  val : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (q : Coarse T R), t.Open q → Coarse U R
  map : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →+* S) (q : Coarse T R) (h : t.Open q),
    (val q h).push f = val (q.push f) (t.push f h)
  complex : ∀ (q : Coarse T ℂ) (h : t.Open q), (val q h).curve = q.curve

namespace Plot

def source (t : Test T) : Plot t T where
  val q _ := q
  map _ _ _ := rfl
  complex _ _ := rfl

def slot (p : Plot t U) (i : U.Free) : Formula t where
  val q h := (p.val q h).shape i
  map f q h := congrArg (fun x => x.shape i) (p.map f q h)

def node (p : Plot t U) (V : U.Node) : Formula t where
  val q h := (p.val q h).normal V
  map f q h := congrArg (fun x => x.normal V) (p.map f q h)

theorem equal (p d : Plot t U) (q : Coarse T R) (h : t.Open q) :
    p.val q h = d.val q h := by
  have e (x : Coarse T ℂ) (o : t.Open x) : p.val x o = d.val x o :=
    Coarse.curve_injective ((p.complex x o).trans (d.complex x o).symm)
  exact Coarse.ext (funext fun i => (p.slot i).equal (d.slot i)
    (fun x o => congrArg (fun z => z.shape i) (e x o)) q h)
    (funext fun V => (p.node V).equal (d.node V)
      (fun x o => congrArg (fun z => z.normal V) (e x o)) q h)

def test (p : Plot t U) (a : Test U) : Formula t where
  val q h := a.val (p.val q h)
  map f q h := by rw [a.map,p.map]

theorem meet (p : Plot t U) (b : InChart t V) (q : Coarse T R) (h : t.Open q) :
    (overlap U V).Open (p.val q h) := by
  apply (p.test (overlap U V)).unit _ q h
  intro x o
  exact overlap_complex.mpr (by rw [p.complex]; exact b x o)

def shape (b : InChart t U) (i : U.Free) : Formula t :=
  Formula.read (first i.1) i.2.val (second i.1) (fun q h =>
    mem_support.mpr (locus_finite (b q h) (anchors i.1) i.2.property.1.1))

def normal (b : InChart t U) (V : U.Node) : Formula t :=
  Formula.read (axis V).i (axis V).j (axis V).k (fun q h =>
    mem_support.mpr (locus_finite (b q h) (axis V).above
      ((U.parent_above V).1 (axis V).below.right)))

theorem shape_complex (b : InChart t U) (q : Coarse T ℂ) (h : t.Open q) :
    (fun i => (shape b i).val q h) = (U.recover q.curve).1 := by
  funext i
  rw [shape,Formula.read_complex]; rfl

theorem normal_complex (b : InChart t U) (q : Coarse T ℂ) (h : t.Open q) :
    (fun V => (normal b V).val q h) = U.normals q.curve := by
  funext V
  rw [normal,Formula.read_complex]; rfl

def guard (b : InChart t U) : Formula t where
  val q h := denominator (fun i => (shape b i).val q h) (fun V => (normal b V).val q h)
  map f q h := by
    rw [denominator_map]
    simp only [Function.comp_def,Formula.map]

theorem guard_unit (b : InChart t U) (q : Coarse T ℂ) (h : t.Open q) :
    IsUnit ((guard b).val q h) := by
  simp only [guard,shape_complex,normal_complex]
  exact (Coarse.fromCurve _ (b q h)).admissible

def target (b : InChart t U) : Plot t U where
  val q h := ⟨fun i => (shape b i).val q h,fun V => (normal b V).val q h,
    (guard b).unit (guard_unit b) q h⟩
  map f q h := Coarse.ext (funext fun i => (shape b i).map f q h)
    (funext fun V => (normal b V).map f q h)
  complex q h :=
    let y : Coarse U ℂ := ⟨fun i => (shape b i).val q h,fun V => (normal b V).val q h,
      guard_unit b q h⟩
    have e : y = Coarse.fromCurve _ (b q h) :=
      Coarse.ext (shape_complex b q h) (normal_complex b q h)
    (congrArg Coarse.curve e).trans (Coarse.curve_fromCurve _ _)

end Plot

end LeanK6.Divisibility.RootAlgebra
end
