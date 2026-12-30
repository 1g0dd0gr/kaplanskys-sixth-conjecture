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

public import LeanK6.TensorNorms.TensorTrees.Steps
public import LeanK6.TensorNorms.TensorTrees.Simple
public import LeanK6.TensorNorms.Filtrations.Natural

/-! # Naturality of the two crossings on arbitrary tensor words -/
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

theorem Displays.braid_all (u v : W S) (a c d : S) (i : (copies D F u).I a)
    (j : (copies D F v).I c) (l : Fin (F.n (a,c,d))) :
    cross (X u).A (X v).R * (((P.atWord u).u a i ⊗ₖ (P.atWord v).u c j) * P.tri.u a c d l) =
      ∑ r, D.crossing F x a c d r l • (P.atWord (v.tensor u)).u d ⟨c,a,j,i,r⟩ := by
  rw [← Matrix.mul_assoc, ← natural_two (A := (L a).A) (A' := (X u).A)
    (R := (L c).R) (R' := (X v).R) _ _ ((P.atWord u).hu a i).2 ((P.atWord v).hu c j).1,
    Matrix.mul_assoc,h.braid]
  simp only [Matrix.mul_sum,Matrix.mul_smul,P.join_u]

theorem Displays.unbraid_all (u v : W S) (a c d : S) (i : (copies D F u).I a)
    (j : (copies D F v).I c) (l : Fin (F.n (c,a,d))) :
    inverseCross (X u).A (X v).R (antipode (read b)) *
      (((P.atWord v).u c j ⊗ₖ (P.atWord u).u a i) * P.tri.u c a d l) =
      ∑ r, D.uncrossing F x a c d r l • (P.atWord (u.tensor v)).u d ⟨a,c,i,j,r⟩ := by
  rw [← Matrix.mul_assoc, ← inverse_natural (A := (L a).A) (A' := (X u).A)
    (R := (L c).R) (R' := (X v).R) (read_reverse b hb hs) _ _
    ((P.atWord u).hu a i).2 ((P.atWord v).hu c j).1, Matrix.mul_assoc,h.unbraid]
  simp only [Matrix.mul_sum,Matrix.mul_smul,P.join_u]

end Setup
end LeanK6.Tree
