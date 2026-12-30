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

public import LeanK6.Moduli.Stacks.Properness.CoordinateRing
public import LeanK6.Moduli.Stacks.Presentations.Product
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace LeanK6.Divisibility.Algebraic
open Affine

variable {K : Type} [Field K] [Algebra ℂ K] (O : ValuationSubring K)
    [Algebra ℂ O] [IsScalarTower ℂ O K] {X Y : Affine} {f : Regular X Y}

theorem Regular.IsFinite.integral (hf : f.IsFinite) (x : X.Pt K) (y : Y.Pt O)
    (h : f.app x = generic O y) (a : X.Coord) : IsIntegral O (evaluate x a) := by
  let := f.pullCoord.toRingHom.toAlgebra
  have hcomp : (algebraMap O K).comp (evaluate y).toRingHom =
      (evaluate x).toRingHom.comp (algebraMap Y.Coord X.Coord) := by
    have he : (IsScalarTower.toAlgHom ℂ O K).comp (evaluate y) =
        (evaluate x).comp f.pullCoord := by
      rw [comp_evaluate,f.evaluate_pullCoord,h]
    exact congrArg AlgHom.toRingHom he
  exact IsIntegral.map_of_comp_eq (evaluate y).toRingHom (evaluate x).toRingHom hcomp
    (RingHom.Finite.to_isIntegral hf a)

theorem Regular.IsFinite.extension (hf : f.IsFinite) (x : X.Pt K) (y : Y.Pt O)
    (h : f.app x = generic O y) :
    ∃! z : X.Pt O, f.app z = y ∧ generic O z = x := by
  have hO (i : X.I) : x.val i ∈ O := by
    have hi := hf.integral O x y h (X.universal.val i)
    rw [evaluate_coord] at hi
    obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hi
    exact ha ▸ a.property
  obtain ⟨z,hz⟩ := (generic_iff O x).mpr hO
  refine ⟨z,⟨generic_injective O ?_,hz⟩,fun w hw => generic_injective O (hw.2.trans hz.symm)⟩
  exact (f.generic_app O z).trans ((congrArg f.app hz).trans h)

theorem Affine.generic_pair (x : X.Pt O) (y : Y.Pt O) :
    generic O (pair x y) = pair (generic O x) (generic O y) := by
  apply Subtype.ext
  funext i
  cases i <;> rfl

variable {R U : Affine} {s t : Regular R U}

def FiniteDiagonal (s t : Regular R U) : Prop := (s.pair t).IsFinite

theorem FiniteDiagonal.extension (hf : FiniteDiagonal s t) :
    UniqueDiagonalExtension s t := by
  intro L _ _ P _ _ x y r hs ht
  have he : (s.pair t).app r = generic P (pair x y) := by
    rw [Regular.pair_app,hs,ht,generic_pair]
  obtain ⟨z,⟨h,hz⟩,_⟩ := Regular.IsFinite.extension P hf r (pair x y) he
  rw [Regular.pair_app] at h
  exact ⟨z,⟨congrArg left h,congrArg right h,hz⟩,
    fun w hw => generic_injective P (hw.2.2.trans hz.symm)⟩

theorem FiniteDiagonal.valuative (hf : FiniteDiagonal s t) :
    ValuativeDiagonal s t := hf.extension.valuative

end LeanK6.Divisibility.Algebraic
end
