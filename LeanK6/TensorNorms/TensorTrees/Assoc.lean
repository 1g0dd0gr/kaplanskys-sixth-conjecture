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

public import LeanK6.TensorNorms.TensorTrees.DualAssoc
public import LeanK6.TensorNorms.TensorTrees.Steps
public import LeanK6.TensorNorms.TensorTrees.Permutations

/-! # Transfer through the associator and its inverse -/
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

theorem Displays.forward_all (w v u : W S) (a c d e f : S)
    (i : (copies D F w).I a) (j : (copies D F v).I c) (l : (copies D F u).I d)
    (r : Fin (F.n (a,c,f))) (s : Fin (F.n (f,d,e))) :
    perm K (Equiv.prodAssoc (X w).V (X v).V (X u).V) * (((((P.atWord w).u a i ⊗ₖ (P.atWord v).u c j) * P.tri.u a c f r) ⊗ₖ (P.atWord u).u d l) * P.tri.u f d e s) =
      ∑ y : F.Right a c d e, (D.assoc F x).m a c d e y ⟨f,r,s⟩ •
        (P.atWord (w.tensor (v.tensor u))).u e ⟨a,y.1,i,⟨c,d,j,l,y.2.1⟩,y.2.2⟩ := by
  have h0 := h.assoc.left a c d e ⟨f,r,s⟩
  unfold Trivalent.L at h0
  dsimp only at h0
  rw [associate_column, h0]
  simp only [Matrix.mul_sum,Matrix.mul_smul,Trivalent.R,right_column, P.join_u]

theorem Displays.back_all (w v u : W S) (a c d e f : S)
    (i : (copies D F w).I a) (j : (copies D F v).I c) (l : (copies D F u).I d)
    (r : Fin (F.n (a,c,f))) (s : Fin (F.n (f,d,e))) :
    (P.tri.p f d e s * ((P.tri.p a c f r * ((P.atWord w).p a i ⊗ₖ (P.atWord v).p c j)) ⊗ₖ (P.atWord u).p d l)) * perm K (Equiv.prodAssoc (X w).V (X v).V (X u).V).symm =
      ∑ y : F.Right a c d e, (D.assoc F x).inv a c d e ⟨f,r,s⟩ y •
        (P.atWord (w.tensor (v.tensor u))).p e ⟨a,y.1,i,⟨c,d,j,l,y.2.1⟩,y.2.2⟩ := by
  have h0 := h.back a c d e ⟨f,r,s⟩
  unfold Trivalent.Q at h0
  dsimp only at h0
  rw [associate_row, h0]
  simp only [Matrix.sum_mul,Matrix.smul_mul,Trivalent.P,right_row, P.join_p]


end Setup
end LeanK6.Tree
