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

public import LeanK6.TensorNorms.TensorTrees.Components
public import LeanK6.TensorNorms.TensorTrees.Setup

/-! # Recovering a row or column from its components -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree.Frame
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module Matrix
open LeanK6.Simple
set_option maxHeartbeats 120000
variable {S K ι : Type} [Field K] [Fintype ι] {t : Table ι} {x : Slot ι → K}
    [Fintype S] [DecidableEq S] {L : S → Letter.{0} t x}
    {X Y : Letter.{0} t x} {A B : Copies S}
    (P : Frame A L X) (Q : Frame B L Y)
    (H : Family L)

include H in
theorem expand_column (a : S) {f : Matrix X.V (L a).V K} (hf : f ∈ Maps (L a) X)
    (v : A.I a → K) (he : ∀ i, P.p a i * f = v i • 1) :
    f = ∑ i, v i • P.u a i := by
  conv_lhs => rw [← Matrix.one_mul f,← P.complete,Matrix.sum_mul]
  rw [Fintype.sum_eq_single a]
  · simp only [Matrix.sum_mul,Matrix.mul_assoc,he,Matrix.mul_smul,Matrix.mul_one]
  · intro b h
    rw [Matrix.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.mul_assoc,H.off a b (Ne.symm h) _ (Maps.comp (P.hp b i) hf),Matrix.mul_zero]

include H in
theorem expand_row (a : S) {f : Matrix (L a).V X.V K} (hf : f ∈ Maps X (L a))
    (v : A.I a → K) (he : ∀ i, f * P.u a i = v i • 1) :
    f = ∑ i, v i • P.p a i := by
  conv_lhs => rw [← Matrix.mul_one f,← P.complete,Matrix.mul_sum]
  rw [Fintype.sum_eq_single a]
  · simp only [Matrix.mul_sum,← Matrix.mul_assoc,he,Matrix.smul_mul,Matrix.one_mul]
  · intro b h
    rw [Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Matrix.mul_assoc,H.off b a h _ (Maps.comp hf (P.hu b i)),Matrix.zero_mul]

variable {I : Type} [Fintype I] {f : Matrix Y.V X.V K}
    {a : S} {i : B.I a} {j : A.I a}

theorem part_of_column (d : I → B.I a) (s : I → K)
    (hf : f * P.u a j = ∑ l, s l • Q.u a (d l)) :
    P.part Q f a i j = ∑ l, s l • (if i = d l then (1 : Matrix (L a).V (L a).V K) else 0) := by
  rw [part,Matrix.mul_assoc,hf,Matrix.mul_sum]
  simp only [Matrix.mul_smul,Q.dual]

theorem part_of_row (d : I → A.I a) (s : I → K)
    (hf : Q.p a i * f = ∑ l, s l • P.p a (d l)) :
    P.part Q f a i j = ∑ l, s l • (if d l = j then (1 : Matrix (L a).V (L a).V K) else 0) := by
  rw [part,hf,Matrix.sum_mul]
  simp only [Matrix.smul_mul,P.dual]

end LeanK6.Tree.Frame
