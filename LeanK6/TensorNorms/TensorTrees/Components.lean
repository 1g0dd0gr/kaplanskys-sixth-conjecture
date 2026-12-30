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

public import LeanK6.TensorNorms.TensorTrees.Frame

/-! # Composition and trace computed in matrix units -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree.Frame
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple
set_option maxHeartbeats 130000

variable {S K ι : Type} [Field K] [Fintype ι] {t : Table ι} {x : Slot ι → K}
    [Fintype S] [DecidableEq S] {L : S → Letter.{0} t x}
    {X Y Z : Letter.{0} t x} {A B C : Copies S}
    (P : Frame A L X) (Q : Frame B L Y) (R : Frame C L Z)
    (H : Family L)

def part (f : Matrix Y.V X.V K) (a : S) (i : B.I a) (j : A.I a) :=
  Q.p a i * f * P.u a j

theorem part_scalar (f : Maps X Y) (a : S) (i : B.I a) (j : A.I a) :
    P.part Q f.val a i j = (P.basis Q H).repr f ⟨a,i,j⟩ • 1 :=
  P.component Q H f a i j

theorem part_id (a : S) (i j : A.I a) :
    P.part P 1 a i j = if i = j then 1 else 0 := by
  rw [part,Matrix.mul_one,P.dual]

include Q H in
theorem part_mul {f : Matrix Y.V X.V K} {g : Matrix Z.V Y.V K}
    (hf : f ∈ Maps X Y) (a : S) (i : C.I a) (j : A.I a) :
    P.part R (g * f) a i j =
      ∑ h, Q.part R g a i h * P.part Q f a h j := by
  have he : (∑ h, Q.u a h * P.part Q f a h j) = f * P.u a j := by
    conv_rhs => rw [← Matrix.one_mul (f * _),← Q.complete,Matrix.sum_mul]
    rw [Fintype.sum_eq_single a]
    · simp only [part,Matrix.sum_mul,Matrix.mul_assoc]
    · intro c h
      rw [Matrix.sum_mul]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hz := H.off a c (Ne.symm h) _ (Maps.comp (Q.hp c l) (Maps.comp hf (P.hu a j)))
      rw [Matrix.mul_assoc,hz,Matrix.mul_zero]
  conv_lhs => rw [part,← Matrix.mul_assoc,Matrix.mul_assoc _ f,← he,Matrix.mul_sum]
  exact Finset.sum_congr rfl fun l _ => (Matrix.mul_assoc _ _ _).symm

theorem trace_parts (f : Matrix X.V X.V K) :
    trace f = ∑ a, ∑ i, trace (P.part P f a i i) := by
  conv_lhs => rw [← Matrix.one_mul f,← P.complete,Matrix.sum_mul,trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.sum_mul,trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc,trace_mul_comm]
  rfl

theorem trace_repr (f : Maps X X) :
    trace f.val = ∑ a, ∑ i, (P.basis P H).repr f ⟨a,i,i⟩ * (Fintype.card (L a).V : K) := by
  rw [P.trace_parts]
  simp only [P.part_scalar P H,trace_smul,trace_one,smul_eq_mul]

end LeanK6.Tree.Frame
