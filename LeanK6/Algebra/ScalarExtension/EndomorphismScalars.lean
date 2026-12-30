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

/-! # Schur's lemma after scalar extension, tested by linear functionals -/
@[expose] public section
noncomputable section
namespace LeanK6.ChangeField
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Structure

variable {k E ι : Type} [Field k] [Field E] [Algebra k E]
    [Fintype ι] {t : Table ι} {x : Slot ι → k} {y : Slot ι → E}
    (h : algebraMap k E ∘ x = y)

theorem coefficients_ext {a b : E} (h : ∀ f : E →ₗ[k] k, f a = f b) : a = b := by
  let B := Module.Free.chooseBasis k E
  apply B.repr.injective
  ext i
  exact h (B.coord i)

section
variable {A B : Type} [Fintype A] [Fintype B] (f : E →ₗ[k] k)

theorem slice_right (M : Matrix A B E) (N : Matrix B B k) :
    (M * N.map (algebraMap k E)).map f = M.map f * N := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

theorem slice_left (M : Matrix A A k) (N : Matrix A B E) :
    (M.map (algebraMap k E) * N).map f = M * N.map f := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

end

theorem slice_mem {X Y : Letter.{0} t x} (F : Matrix Y.V X.V E)
    (hF : F ∈ Maps (send (algebraMap k E) h X) (send (algebraMap k E) h Y)) (f : E →ₗ[k] k) :
    F.map f ∈ Maps X Y := by
  constructor
  · intro a
    rw [← slice_right f,← slice_left f]
    exact congrArg (fun M => M.map f) (hF.1 a)
  · intro a
    rw [← slice_right f,← slice_left f]
    exact congrArg (fun M => M.map f) (hF.2 a)

variable {S : Type} [Fintype S] {L : S → Letter.{0} t x} (A : Family L)

include A
theorem send_schur (a : S) (F : Matrix (L a).V (L a).V E)
    (hF : F ∈ Maps (send (algebraMap k E) h (L a)) (send (algebraMap k E) h (L a))) :
    ∃ z : E, F = z • 1 := by
  obtain ⟨r⟩ := A.pos a
  refine ⟨F r r,?_⟩
  ext i j
  apply coefficients_ext (k := k)
  intro f
  obtain ⟨z,hz⟩ := A.schur a _ (slice_mem h F hF f)
  have he (i j : (L a).V) := congrArg (fun M => M i j) hz
  simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] at he ⊢
  by_cases e : i = j
  · subst i
    simp [he]
  · simp [e,he]

theorem send_off (a c : S) (ha : a ≠ c) (F : Matrix (L c).V (L a).V E)
    (hF : F ∈ Maps (send (algebraMap k E) h (L a)) (send (algebraMap k E) h (L c))) :
    F = 0 := by
  ext i j
  apply coefficients_ext (k := k)
  intro f
  have he := A.off a c ha _ (slice_mem h F hF f)
  rw [Matrix.zero_apply,map_zero]
  exact congrArg (fun M => M i j) he

end LeanK6.ChangeField
