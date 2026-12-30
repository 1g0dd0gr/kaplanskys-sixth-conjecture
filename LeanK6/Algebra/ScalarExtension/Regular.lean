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

public import LeanK6.Algebra.ScalarExtension.Letters

/-! # Columns of the regular representation after a scalar extension

A representation over the larger field is a representation of the original
presented algebra with coefficients in a matrix algebra. Its columns give
nonzero maps from the extended regular module.
-/
@[expose] public section
noncomputable section
namespace LeanK6.ChangeField
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Structure
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {k E ι : Type} [Field k] [Field E] [Algebra k E]
    [Fintype ι] {t : Table ι} {x : Slot ι → k} {y : Slot ι → E}
    (h : algebraMap k E ∘ x = y)

section
variable {A I V : Type} [Ring A] [Algebra k A] [Fintype I] [DecidableEq I]
    [Fintype V] [DecidableEq V] (B : Basis I k A) (r : A →ₐ[k] Matrix V V E)

def column (v : V) : Matrix V I E := Matrix.of fun i j => r (B j) i v

theorem expand_action (a : A) (v w : V) :
    ∑ i, r (B i) w v * algebraMap k E (B.repr a i) = r a w v := by
  have he := congrArg r (B.sum_repr a)
  rw [map_sum] at he
  refine Eq.trans ?_ (congrArg (fun M => M w v) he)
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,Matrix.smul_apply,Algebra.smul_def,mul_comm]

theorem column_nonzero (v : V) : column B r v ≠ 0 := by
  intro hz
  have hh (i : I) : r (B i) v v = 0 := congrArg (fun M => M v i) hz
  have he := expand_action B r 1 v v
  apply zero_ne_one (α := E)
  simpa only [hh,zero_mul,Finset.sum_const_zero,map_one,Matrix.one_apply_eq] using he

theorem column_intertwines (v : V) (a : A) :
    column B r v * (Algebra.leftMulMatrix B a).map (algebraMap k E) =
    r a * column B r v := by
  ext w j
  simp only [column,Matrix.mul_apply,Matrix.of_apply,Matrix.map_apply,Algebra.leftMulMatrix_eq_repr_mul]
  rw [expand_action,map_mul,Matrix.mul_apply]

end

section
variable (Y : Letter.{0} t y)

theorem rescale {I : Type} (c : k) (M : Matrix I I E) :
    c • M = (algebraMap k E c) • M := by
  ext i j
  rw [Matrix.smul_apply,Matrix.smul_apply,Algebra.smul_def,smul_eq_mul]

def restrictPair (h : algebraMap k E ∘ x = y) (Y : Letter.{0} t y) :
    Pair t x (Matrix Y.V Y.V E) where
  R := Y.R.mat
  A := Y.A.mat
  unit := by simp only [rescale (k := k) (E := E),map_natCast]; exact Y.R.unit
  mul i j := by simp only [rescale (k := k) (E := E),map_natCast]; exact Y.R.mul i j
  counital := by simp only [rescale (k := k) (E := E),counit_ext _ h]; exact Y.A.counital
  co i j := by simp only [rescale (k := k) (E := E),comul_ext _ h]; exact Y.A.coassoc i j
  mixed i j := by
    simp only [rescale (k := k) (E := E),map_mul,comul_ext _ h,map_natCast]
    exact Y.compatible i j

variable {J : Type} [Fintype J] [DecidableEq J]

def regular (B : Basis J k (Presented t x)) : Letter.{0} t x where
  V := J
  R := (universal t x).onR (Algebra.leftMulMatrix B)
  A := (universal t x).onA (Algebra.leftMulMatrix B)
  compatible := (universal t x).compat _

theorem from_regular (B : Basis J k (Presented t x)) (v : Y.V) :
    ∃ f : Matrix Y.V J E, f ∈ Maps (send (algebraMap k E) h (regular B)) Y ∧ f ≠ 0 := by
  let P := restrictPair h Y
  refine ⟨column B P.lift v,⟨?_,?_⟩,column_nonzero B P.lift v⟩
  · intro i
    have he := column_intertwines B P.lift v (genR t x i)
    rw [P.liftR] at he
    exact he
  · intro i
    have he := column_intertwines B P.lift v (genA t x i)
    rw [P.liftA] at he
    exact he

end

variable {S : Type} [Fintype S] {L : S → Letter.{0} t x}
    {H : Type} [Ring H] [HopfAlgebra k H] {b : Basis ι k H}

theorem hits_decomp {R : S → Letter.{0} t y} {X Y : Letter.{0} t y}
    (Q : Decomp R X) {f : Matrix Y.V X.V E} (hf : f ∈ Maps X Y) (hne : f ≠ 0) :
    ∃ a, ∃ g : Matrix Y.V (R a).V E, g ∈ Maps (R a) Y ∧ g ≠ 0 := by
  by_contra! hz
  apply hne
  have he := congrArg (f * ·) Q.complete
  rw [Matrix.mul_one] at he
  rw [← he,Matrix.mul_sum]
  exact Finset.sum_eq_zero fun a _ => by
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Matrix.mul_assoc,hz a _ (Maps.comp hf (Q.hu a i)),Matrix.zero_mul]

theorem hits (hb : Fits b t) (h : algebraMap k E ∘ read b = y)
    {L : S → Letter.{0} t (read b)} (A : Family L)
    (Y : Letter.{0} t y) (v : Y.V) :
    ∃ a, ∃ f : Matrix Y.V (L a).V E, f ∈ Maps (send (algebraMap k E) h (L a)) Y ∧ f ≠ 0 := by
  haveI := finite_presented hb
  let B := Module.finBasis k (Presented t (read b))
  let Q := sendDecomp _ h (Classical.choice (A.split (regular B)))
  obtain ⟨f,hf,hne⟩ := from_regular h Y B v
  exact hits_decomp Q hf hne

end LeanK6.ChangeField
