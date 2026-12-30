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
public import LeanK6.Divisibility.TensorProducts.CoverSum

/-! # Ordered finite sums of trees -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree.Frame
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Flag.TensorSlots
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] State.sumWord Copies.together
set_option maxHeartbeats 200000

variable {S K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t} [Fintype S] [DecidableEq S]
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    {L : S → Letter.{0} t (read b)} {r : ℕ}
    {X : Fin r → Letter.{0} t (read b)} {A : Fin r → Copies S}

def joint (h : Legal b hb hs) (P : ∀ i, Frame (A i) L (X i)) :
    Frame (Copies.together A) L (State.sumWord X) where
  u a i := insertCell X i.1 * (P i.1).u a i.2
  p a i := (P i.1).p a i.2 * removeCell X i.1
  hu a i := Maps.comp (h (.inc (fun j => .atom (X j)) i.1)) ((P i.1).hu _ _)
  hp a i := Maps.comp ((P i.1).hp _ _) (h (.proj (fun j => .atom (X j)) i.1))
  dual a i j := by
    obtain ⟨i,k⟩ := i
    obtain ⟨j,l⟩ := j
    dsimp only
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (removeCell X i)]
    by_cases hij : j = i
    · subst j
      rw [Site.cell_same,Matrix.one_mul,(P i).dual]
      by_cases he : k = l
      · subst l; simp
      · have hn : (⟨i,k⟩ : (Copies.together A).I a) ≠ ⟨i,l⟩ := fun h =>
          he (eq_of_heq (Sigma.mk.inj h).2)
        rw [ite_eq_right he,ite_eq_right hn]
    · have hn : (⟨i,k⟩ : (Copies.together A).I a) ≠ ⟨j,l⟩ := fun he =>
        hij (congrArg Sigma.fst he).symm
      rw [ite_eq_right hn,Site.cell_diff X i j hij,Matrix.zero_mul,Matrix.mul_zero]
  complete := by
    simp only [Copies.together,Fintype.sum_sigma]
    rw [Finset.sum_comm]
    refine Eq.trans ?_ (LeanK6.TraceBounds.External.cells_total X)
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mul_assoc (insertCell X i),← Matrix.mul_assoc ((P i).u _ _),
      ← Matrix.mul_sum,← Matrix.sum_mul,(P i).complete,Matrix.one_mul]

end LeanK6.Tree.Frame
