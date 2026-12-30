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

public import LeanK6.TensorNorms.TensorTrees.Contract
public import LeanK6.TensorNorms.TensorTrees.Steps
public import LeanK6.TensorNorms.TensorTrees.Tags

/-! # Components of the two caps, including zero multiplicities -/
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


theorem capLeft_part (u : W S) (a c : S)
    (i : (copies D F u).I (D.dual a)) (j : (copies D F u).I c)
    (r : Fin (F.n (a,c,D.unit))) :
    (P.atWord (u.dual.tensor u)).part (P.atWord .unit) (Duality.cap K (X u).V) D.unit ⟨rfl⟩ ⟨a,c,i,j,r⟩ =
    P.ein * Duality.cap K (L a).V *
      ((1 : Matrix (L a).V (L a).V K) ⊗ₖ (P.qout a * ((P.atWord u).p (D.dual a) i * (P.atWord u).u c j))) * P.tri.u a c D.unit r := by
  change P.ein * Duality.cap K (X u).V *
    (((((P.atWord u).p (D.dual a) i)ᵀ * (P.qout a)ᵀ) ⊗ₖ (P.atWord u).u c j) * P.tri.u a c D.unit r) = _
  rw [← Matrix.mul_assoc _ _ (P.tri.u a c D.unit r),Matrix.mul_assoc P.ein,cap_pair,
    Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_transpose,Matrix.mul_assoc (P.qout a),← Matrix.mul_assoc P.ein]

theorem capLeft_off (u : W S) (a c : S)
    (i : (copies D F u).I (D.dual a)) (j : (copies D F u).I c)
    (r : Fin (F.n (a,c,D.unit)))
    (hz : (P.atWord u).p (D.dual a) i * (P.atWord u).u c j = 0) :
    (P.atWord (u.dual.tensor u)).part (P.atWord .unit) (Duality.cap K (X u).V) D.unit ⟨rfl⟩ ⟨a,c,i,j,r⟩ = 0 := by
  rw [P.capLeft_part,hz,Matrix.mul_zero,kronecker_zero,Matrix.mul_zero,Matrix.zero_mul]

theorem Displays.capLeft_on {P : Setup hb hs L D F} {x : D.Entry F → K} (h : P.Displays x)
    (u : W S) (a : S) (i : (copies D F u).I (D.dual a))
    (r : Fin (F.n (a,D.dual a,D.unit))) :
    (P.atWord (u.dual.tensor u)).part (P.atWord .unit) (Duality.cap K (X u).V) D.unit ⟨rfl⟩ ⟨a,D.dual a,i,i,r⟩ =
      D.projection F x (.cup a) r • 1 := by
  rw [P.capLeft_part,(P.atWord u).dual,if_pos rfl,Matrix.mul_one]
  exact h.down (.cup a) r

theorem cap_part (u : W S) (a c : S)
    (i : (copies D F u).I (D.dual a)) (j : (copies D F u).I c)
    (r : Fin (F.n (c,a,D.unit))) :
    (P.atWord (u.tensor u.dual)).part (P.atWord .unit) (Duality.cap K (X u).V) D.unit ⟨rfl⟩ ⟨c,a,j,i,r⟩ =
    P.ein * Duality.cap K (L a).V *
      ((P.qout a * ((P.atWord u).p (D.dual a) i * (P.atWord u).u c j)) ⊗ₖ (1 : Matrix (L a).V (L a).V K)) * P.tri.u c a D.unit r := by
  change P.ein * Duality.cap K (X u).V *
    (((P.atWord u).u c j ⊗ₖ (((P.atWord u).p (D.dual a) i)ᵀ * (P.qout a)ᵀ)) * P.tri.u c a D.unit r) = _
  rw [← Matrix.mul_assoc _ _ (P.tri.u c a D.unit r),Matrix.mul_assoc P.ein,cap_opposite,
    Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_transpose,Matrix.mul_assoc (P.qout a),← Matrix.mul_assoc P.ein]

theorem cap_off (u : W S) (a c : S)
    (i : (copies D F u).I (D.dual a)) (j : (copies D F u).I c)
    (r : Fin (F.n (c,a,D.unit)))
    (hz : (P.atWord u).p (D.dual a) i * (P.atWord u).u c j = 0) :
    (P.atWord (u.tensor u.dual)).part (P.atWord .unit) (Duality.cap K (X u).V) D.unit ⟨rfl⟩ ⟨c,a,j,i,r⟩ = 0 := by
  rw [P.cap_part,hz,Matrix.mul_zero,zero_kronecker,Matrix.mul_zero,Matrix.zero_mul]

theorem Displays.cap_on {P : Setup hb hs L D F} {x : D.Entry F → K} (h : P.Displays x)
    (u : W S) (a : S) (i : (copies D F u).I (D.dual a))
    (r : Fin (F.n (D.dual a,a,D.unit))) :
    (P.atWord (u.tensor u.dual)).part (P.atWord .unit) (Duality.cap K (X u).V) D.unit ⟨rfl⟩ ⟨D.dual a,a,i,i,r⟩ =
      D.projection F x (.opposite a) r • 1 := by
  rw [P.cap_part,(P.atWord u).dual,if_pos rfl,Matrix.mul_one]
  exact h.down (.opposite a) r


end Setup
end LeanK6.Tree
