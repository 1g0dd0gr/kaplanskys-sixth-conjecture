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

public import LeanK6.TensorNorms.TensorTrees.Permutations
public import LeanK6.TensorNorms.TensorTrees.Steps
public import LeanK6.TensorNorms.TensorTrees.Simple

/-! # Expansions for left and right unit isomorphisms -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Fusion LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra LeanK6.Flag.TensorSlots.State.sumWord copies Copies.product Copies.singleton Copies.flip Copies.family Copies.together
set_option maxHeartbeats 200000

variable {S K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} [Fintype S] [DecidableEq S]
    (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (L : S → Letter.{0} t (read b)) (D : Shape S) (F : Rules S)

namespace Setup
variable {hb hs L D F} (P : Setup hb hs L D F)

local notation "X" => W.obj hs L hb

variable {P} {x : D.Entry F → K} (h : P.Displays x)
include h

theorem Displays.left_all (u : W S) (a : S) (j : (copies D F u).I a) :
    perm K (Equiv.punitProd (X u).V).symm * (P.atWord u).u a j =
      ∑ i : Fin (F.n (D.unit,a,a)), D.inclusion F x (.left a) i •
        (P.atWord ((.unit : W S).tensor u)).u a ⟨D.unit,a,⟨rfl⟩,j,i⟩ := by
  have h0 : P.eout * P.ein = 1 := P.eta.fg
  rw [left_unit_column h0]
  have hl := h.left a
  rw [up] at hl
  rw [hl]
  simp only [Matrix.mul_sum,Matrix.mul_smul,P.join_u,P.unit_u,eout]
  rfl

theorem Displays.leftOut_all (u : W S) (a : S) (j : (copies D F u).I a) :
    (P.atWord u).p a j * perm K (Equiv.punitProd (X u).V) =
      ∑ i : Fin (F.n (D.unit,a,a)), D.projection F x (.left a) i •
        (P.atWord ((.unit : W S).tensor u)).p a ⟨D.unit,a,⟨rfl⟩,j,i⟩ := by
  have h0 : P.eout * P.ein = 1 := P.eta.fg
  rw [left_unit_row h0]
  have hl := h.leftOut a
  rw [down] at hl
  rw [hl]
  simp only [Matrix.sum_mul,Matrix.smul_mul,P.join_p,P.unit_p,ein]
  rfl

theorem Displays.right_all (u : W S) (a : S) (j : (copies D F u).I a) :
    perm K (Equiv.prodPUnit (X u).V).symm * (P.atWord u).u a j =
      ∑ i : Fin (F.n (a,D.unit,a)), D.inclusion F x (.right a) i •
        (P.atWord (u.tensor .unit)).u a ⟨a,D.unit,j,⟨rfl⟩,i⟩ := by
  have h0 : P.eout * P.ein = 1 := P.eta.fg
  rw [right_unit_column h0]
  have hl := h.right a
  rw [up] at hl
  rw [hl]
  simp only [Matrix.mul_sum,Matrix.mul_smul,P.join_u,P.unit_u,eout]
  rfl

theorem Displays.rightOut_all (u : W S) (a : S) (j : (copies D F u).I a) :
    (P.atWord u).p a j * perm K (Equiv.prodPUnit (X u).V) =
      ∑ i : Fin (F.n (a,D.unit,a)), D.projection F x (.right a) i •
        (P.atWord (u.tensor .unit)).p a ⟨a,D.unit,j,⟨rfl⟩,i⟩ := by
  have h0 : P.eout * P.ein = 1 := P.eta.fg
  rw [right_unit_row h0]
  have hl := h.rightOut a
  rw [down] at hl
  rw [hl]
  simp only [Matrix.sum_mul,Matrix.smul_mul,P.join_p,P.unit_p,ein]
  rfl


end Setup
end LeanK6.Tree
