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

public import LeanK6.TensorNorms.TensorTrees.Simple

/-! # The inverse matrix expands the rows of the first tree -/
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

abbrev triple (hb : Fits b t) (L : S → Letter.{0} t (read b)) (a c d : S) := tensor b hb (L a) (tensor b hb (L c) (L d))

theorem Q_mem (a c d e : S) (i : F.Left a c d e) :
    P.tri.Q a c d e i ∈ Maps (triple hb L a c d) (L e) := by
  obtain ⟨f,j,r⟩ := i
  have h := Maps.comp (Maps.comp (P.hp f d e r)
    (Maps.tensor b hb (P.hp a c f j) (Maps.ident (L d))))
    (P.legal (.assocInv (.atom (L a)) (.atom (L c)) (.atom (L d))))
  rw [mul_perm_mat] at h
  exact h

theorem R_mem (a c d e : S) (i : F.Right a c d e) :
    P.tri.R a c d e i ∈ Maps (L e) (triple hb L a c d) :=
  Maps.comp (Maps.tensor b hb (Maps.ident (L a)) (P.hu c d i.1 i.2.1))
    (P.hu a i.1 e i.2.2)

variable {P} {x : D.Entry F → K} (h : P.Displays x)

include h in
theorem Displays.back (a c d e : S) (i : F.Left a c d e) :
    P.tri.Q a c d e i =
      ∑ j, (D.assoc F x).inv a c d e i j • P.tri.P a c d e j := by
  calc
    P.tri.Q a c d e i =
        P.tri.Q a c d e i * (∑ f, ∑ j, P.tri.R a c d f j * P.tri.P a c d f j) := by
      rw [P.tri.Rcomplete,Matrix.mul_one]
    _ = _ := by
      rw [Matrix.mul_sum,Fintype.sum_eq_single e]
      · simp only [Matrix.mul_sum,← Matrix.mul_assoc,h.assoc.dual,Matrix.smul_mul,Matrix.one_mul]
      · intro f he
        rw [Matrix.mul_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Matrix.mul_assoc,P.family.off f e he _
          (Maps.comp (P.Q_mem a c d e i) (P.R_mem a c d f j)),Matrix.zero_mul]

end Setup
end LeanK6.Tree
