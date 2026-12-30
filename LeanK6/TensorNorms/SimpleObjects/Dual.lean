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

public import LeanK6.TensorNorms.SimpleObjects.Unit
public import LeanK6.TensorNorms.SimpleObjects.Ribbon

/-!
# Transposed morphisms and representatives of dual simples
-/
@[expose] public section
noncomputable section
namespace LeanK6.Simple
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
attribute [local implicit_reducible] Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
open LeanK6.Flag.TensorSlots

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}

theorem transpose_maps (b : Basis ι K H) (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    {U V : Obj (t := t) b} {f : Matrix V.V U.V K} (hf : f ∈ Maps U V) :
    fᵀ ∈ Maps (dual b hb hs V) (dual b hb hs U) := by
  constructor
  · intro a
    change fᵀ * (TraceBounds.Center.dual b hb V.R).mat a =
      (TraceBounds.Center.dual b hb U.R).mat a * fᵀ
    rw [TraceBounds.Center.dual_entry,TraceBounds.Center.dual_entry,
      ← Matrix.transpose_mul,← Matrix.transpose_mul]
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,hf.1 _]
  · intro a
    change fᵀ * (TraceBounds.Center.dualCo b V.A).mat a =
      (TraceBounds.Center.dualCo b U.A).mat a * fᵀ
    simp only [TraceBounds.Center.dualCo,← Matrix.transpose_mul,Matrix.mul_sum,
      Matrix.sum_mul,Matrix.smul_mul,Matrix.mul_smul,hf.2 _]

namespace Legal
variable (h : Legal b hb hs)
    {U V : Obj (t := t) b}

include h in
theorem from_dual {f : Matrix V.V U.V K} (hf : f ∈ Maps (dual b hb hs U) (dual b hb hs V)) :
    fᵀ ∈ Maps V U := by
  have hp := Maps.comp (Maps.comp (h (.pivotInv (.atom U))) (transpose_maps b hb hs hf))
    (h (.pivot (.atom V)))
  change (1 : Matrix U.V U.V K) * fᵀ * (1 : Matrix V.V V.V K) ∈ Maps V U at hp
  rwa [Matrix.one_mul,Matrix.mul_one] at hp

include h in
theorem transpose_pair {f : Matrix V.V U.V K} (hf : f ∈ Maps U (dual b hb hs V)) :
    fᵀ ∈ Maps V (dual b hb hs U) := by
  have hp := Maps.comp (transpose_maps b hb hs hf) (h (.pivot (.atom V)))
  change fᵀ * (1 : Matrix V.V V.V K) ∈ Maps V (dual b hb hs U) at hp
  rwa [Matrix.mul_one] at hp

include h in
theorem transpose_inverse {f : Matrix V.V U.V K} (hf : f ∈ Maps (dual b hb hs U) V) :
    fᵀ ∈ Maps (dual b hb hs V) U := by
  have hp := Maps.comp (h (.pivotInv (.atom U))) (transpose_maps b hb hs hf)
  change (1 : Matrix U.V U.V K) * fᵀ ∈ Maps (dual b hb hs V) U at hp
  rwa [Matrix.one_mul] at hp

def transpose_iso (q : Iso U (dual b hb hs V)) : Iso V (dual b hb hs U) where
  f := q.fᵀ
  g := q.gᵀ
  hf := h.transpose_pair q.hf
  hg := h.transpose_inverse q.hg
  fg := by simpa only [Matrix.transpose_mul,Matrix.transpose_one] using! congrArg Matrix.transpose q.gf
  gf := by simpa only [Matrix.transpose_mul,Matrix.transpose_one] using! congrArg Matrix.transpose q.fg

end Legal

namespace Family
variable {S : Type} [Fintype S] {L : S → Letter.{0} t (read b)} (A : Family L)
    (h : Legal b hb hs)

include A in
theorem determine (a c : S) (q : Iso (L a) (L c)) : a = c := by
  by_contra he
  obtain ⟨i⟩ := A.pos a
  have hi := q.gf
  rw [A.off a c he _ q.hf,Matrix.mul_zero] at hi
  simpa using congrArg (fun M => M i i) hi

include A h in
theorem dual_simple (a : S) (f : Matrix (L a).V (L a).V K)
    (hf : f ∈ Maps (dual b hb hs (L a)) (dual b hb hs (L a))) :
    ∃ z : K, f = z • 1 := by
  obtain ⟨z,hz⟩ := A.schur a _ (h.from_dual hf)
  refine ⟨z,?_⟩
  simpa only [transpose_transpose,transpose_smul,transpose_one] using! congrArg Matrix.transpose hz

include A h in
theorem dual_label (a : S) : ∃ c, Nonempty (Iso (L c) (dual b hb hs (L a))) := by
  obtain ⟨P⟩ := A.split (dual b hb hs (L a))
  haveI : Nonempty (dual b hb hs (L a)).V := A.pos a
  exact P.isomorphic A (A.dual_simple h a)

end Family
end LeanK6.Simple
