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

public import LeanK6.Moduli.RootStacks.BoundaryDivisors.Thick

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 4800

namespace LeanK6.Divisibility.RootAlgebra
open Algebraic MvPolynomial
open scoped Classical

open Moduli Moduli.Tree

namespace Slice
variable {m r : ℕ} {T : Tree m} (V : T.Node)
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

def unroot (x : Slice T r R) : Slice T 1 R where
  shape := x.shape
  root := x.base.normal
  admissible := by simp only [pow_one]; exact x.base.admissible

omit [Algebra ℂ R] in
theorem unroot_base (x : Slice T r R) : x.unroot.base = x.base :=
  Coarse.ext rfl (funext fun _ => pow_one _)

omit [Algebra ℂ R] [Algebra ℂ S] in
theorem unroot_natural (x : Slice T r R) (f : R →+* S) :
    (x.push f).unroot = x.unroot.push f :=
  ext rfl (funext fun i => (map_pow f (x.root i) r).symm)

def forgetMap (T : Tree m) (r : ℕ) : Ring T 1 →ₐ[ℂ] Ring T r := (universal T r).unroot.eval

theorem forget_eval (x : Slice T r R) : x.eval.comp (forgetMap T r) = x.unroot.eval := by
  rw [forgetMap,← eval_push,← unroot_natural,universal_eval]

def parameter (r : ℕ) : Ring T r := (universal T r).root V

theorem eval_parameter (x : Slice T r R) : x.eval (parameter V r) = x.root V :=
  congrArg (fun z => z.root V) x.universal_eval

theorem forget_parameter (r : ℕ) : forgetMap T r (parameter V 1) = parameter V r ^ r :=
  eval_parameter V (universal T r).unroot

theorem regular_parameter (r : ℕ) : parameter V r ∈ nonZeroDivisors (Ring T r) :=
  Principal.regular (sliceDenom T r) (Sum.inr V)

def divisorIdeal (r : ℕ) : Ideal (Ring T r) := Ideal.span {parameter V r}

abbrev divisor (r : ℕ) := Principal.face (sliceDenom T r) {Sum.inr V}

theorem divisor_eq (r : ℕ) :
    divisorIdeal V r = Principal.faceIdeal (sliceDenom T r) {Sum.inr V} := by
  rw [Principal.faceIdeal,Set.image_singleton]
  rfl

theorem divisor_radical (r : ℕ) : (divisorIdeal V r).IsRadical := by
  rw [divisor_eq]
  exact Principal.face_radical _ _

theorem divisor_power (r : ℕ) :
    (divisorIdeal V 1).map (forgetMap T r).toRingHom = divisorIdeal V r ^ r := by
  rw [divisorIdeal,Ideal.map_span,Set.image_singleton,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,forget_parameter,divisorIdeal,Ideal.span_singleton_pow]

theorem pullback_reduced (r : ℕ) [NeZero r] :
    ((divisorIdeal V 1).map (forgetMap T r).toRingHom).radical = divisorIdeal V r := by
  rw [divisor_power,Ideal.radical_pow _ (NeZero.ne r)]
  exact Ideal.radical_eq_iff.mpr (divisor_radical _ _)

theorem smooth_boundary (hm : 2 ≤ m) (r : ℕ) :
    Smooth (divisor V r) (m - 3) := by
  apply Principal.face_smooth
  let e : Principal.Rest {(Sum.inr V : Coordinates T)} ≃
      {x : Coordinates T // x ≠ Sum.inr V} := Equiv.refl _
  refine (@Fintype.card_congr _ _ ?_ _ e).trans ?_
  rw [Fintype.card_subtype_compl (fun x => x = (Sum.inr V : Coordinates T)),
    Fintype.card_subtype_eq,card_coordinates T hm]
  omega

end Slice

end LeanK6.Divisibility.RootAlgebra
end
