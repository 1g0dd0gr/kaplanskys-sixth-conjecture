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

public import LeanK6.LinkInvariants.RibbonTangles.BraidClosure.Interchange
public import LeanK6.Algebra.Splittings.Decomposition

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Resolving an atom into its simple summands (§5.2)
-/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open BraidClosure Module Matrix
open scoped Kronecker TensorProduct

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5200

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {ρ : J ≃ₐ[K] SplitAlg K d}
    {T : Crossing K J} {hs : Function.Involutive (HopfAlgebra.antipode K (A := J))}



open LeanK6.Power.Half LeanK6.TraceBounds.Center
namespace Atomic

variable [∀ i, NeZero (d i)] {X : Type} [Fintype X] [DecidableEq X]
    (R : Action (matrixTable d) K X) (D : ∀ i, Cut (R.pieces.E i))

abbrev Fib (a : Labels R D) := Fin (d a.1)
abbrev SumType := Σ a : Labels R D, Fib R D a

def extend : Matrix X (SumType R D) K :=
  Matrix.of fun x z => col R D z.1 x z.2

def restrict : Matrix (SumType R D) X K :=
  Matrix.of fun z x => row R D z.1 z.2 x

theorem extend_restrict : extend R D * restrict R D = 1 := by
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_sigma]
  change ∑ a, ∑ i, col R D a x i * row R D a i y = _
  simpa only [Matrix.sum_apply,Matrix.mul_apply] using
    congrArg (fun M => M x y) (total R D)

theorem restrict_extend : restrict R D * extend R D = 1 := by
  ext ⟨⟨i,r⟩,a⟩ ⟨⟨j,s⟩,b⟩
  change (row R D ⟨i,r⟩ * col R D ⟨j,s⟩) a b = _
  by_cases h : i = j
  · subst j
    rw [row_col]
    by_cases h : r = s
    · subst s
      simp [Matrix.one_apply]
    simp [h]
  rw [row_col_off R D _ _ h]
  simp [h]

theorem extend_block (i : Labels R D) :
    extend R D * Rep.inj K (Fib R D) i = col R D i := by
  ext x a
  rw [Rep.inj_drop]
  rfl

variable (ρ) (P : J →ₐ[K] Matrix X X K)
local notation "act" => Double.Block.rep (splitBasis ρ) (split_fits ρ) P

theorem extend_hom (M : ∀ i, Cut ((act).pieces.E i)) :
    Rep.Hom (Rep.direct (fun i : Labels act M => Code.simple ρ i.1)) P (extend act M) := by
  intro g
  have comm (a : Labels act M) :
      P g * col act M a = col act M a * Code.simple ρ a.1 g := by
    let f := Double.Block.row (splitBasis ρ)
    have he := LeanK6.TraceBounds.Center.equiv act M f g a
    rw [Double.Block.eval] at he
    have h : LeanK6.TraceBounds.Center.simple f a.1 g = Code.simple ρ a.1 g := by
      ext i j
      rw [Split.simple_eq]
      exact splitBasis_repr ρ g ⟨a.1,i,j⟩
    exact he.trans (congrArg (_ * ·) h)
  ext x ⟨a,k⟩
  rw [← Rep.inj_drop (D := Fib act M) a (P g * extend act M) x k,
    ← Rep.inj_drop (D := Fib act M) a
      (extend act M * Rep.direct (fun i : Labels act M => Code.simple ρ i.1) g) x k,
    Matrix.mul_assoc,Matrix.mul_assoc,Rep.inc (fun i : Labels act M => Code.simple ρ i.1) a g,
    ← Matrix.mul_assoc (extend act M),extend_block]
  exact congrArg (fun M => M x k) (comm a)

theorem factor :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (f : I → Fin n)
      (E : Matrix X (Σ a, Fin (d (f a))) K)
      (F : Matrix (Σ a, Fin (d (f a))) X K),
      E * F = 1 ∧ F * E = 1 ∧
      Rep.Hom (Rep.direct (fun i => Code.simple ρ (f i))) P E := by
  let D := fun i => cut _ ((act).pieces.idem i)
  exact ⟨Labels act D,inferInstance,inferInstance,fun a => a.1,extend act D,restrict act D,
    extend_restrict act D,restrict_extend act D,extend_hom ρ P D⟩

end Atomic
end LeanK6.Ribbon
