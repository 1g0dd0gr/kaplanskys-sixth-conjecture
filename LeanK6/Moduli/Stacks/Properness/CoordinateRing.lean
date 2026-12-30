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

public import LeanK6.Moduli.Stacks.Properness.IntegralPoints
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Algebraic
open MvPolynomial

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B] {X Y : Affine}

namespace Affine

abbrev relations (X : Affine) := Ideal.span (Set.range X.eqn)

abbrev Coord (X : Affine) := MvPolynomial X.I ℂ ⧸ X.relations

def universal (X : Affine) : X.Pt X.Coord :=
  ⟨fun i => Ideal.Quotient.mkₐ ℂ X.relations (MvPolynomial.X i),by
    intro j
    rw [← comp_aeval_apply,aeval_X_left_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))⟩

def evaluate (x : X.Pt A) : X.Coord →ₐ[ℂ] A :=
  Ideal.Quotient.liftₐ X.relations (aeval x.val) (by
    have h : X.relations ≤ RingHom.ker (aeval x.val).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact x.property j
    exact fun _ ha => h ha)

@[simp] theorem evaluate_coord (x : X.Pt A) (i : X.I) :
    evaluate x (X.universal.val i) = x.val i :=
  aeval_X x.val i

theorem push_evaluate (x : X.Pt A) : push (evaluate x) X.universal = x :=
  Subtype.ext (funext (evaluate_coord x))

theorem coord_ext {f g : X.Coord →ₐ[ℂ] A} (h : push f X.universal = push g X.universal) :
    f = g :=
  Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext fun i =>
    congrArg (fun z : X.Pt A => z.val i) h)

theorem comp_evaluate (φ : A →ₐ[ℂ] B) (x : X.Pt A) :
    φ.comp (evaluate x) = evaluate (push φ x) := by
  apply coord_ext
  rw [push_evaluate]
  exact congrArg (push φ) (push_evaluate x)

end Affine

namespace Regular

def pullCoord (f : Regular X Y) : Y.Coord →ₐ[ℂ] X.Coord := Affine.evaluate (f.app X.universal)

theorem evaluate_pullCoord (f : Regular X Y) (x : X.Pt A) :
    (Affine.evaluate x).comp f.pullCoord = Affine.evaluate (f.app x) := by
  rw [pullCoord,Affine.comp_evaluate,push_app,Affine.push_evaluate]

def IsFinite (f : Regular X Y) : Prop := f.pullCoord.toRingHom.Finite

end Regular

end LeanK6.Divisibility.Algebraic
end
