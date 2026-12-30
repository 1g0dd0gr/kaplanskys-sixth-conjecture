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

/-! # Components of the two cups, including zero multiplicities -/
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


theorem cup_part (u : W S) (a c : S)
    (i : (copies D F u).I (D.dual a)) (j : (copies D F u).I c)
    (r : Fin (F.n (a,c,D.unit))) :
    (P.atWord .unit).part (P.atWord (u.dual.tensor u)) (Duality.cup K (X u).V) D.unit ⟨a,c,i,j,r⟩ ⟨rfl⟩ =
    P.tri.p a c D.unit r *
      (((1 : Matrix (L a).V (L a).V K) ⊗ₖ ((P.atWord u).p c j * (P.atWord u).u (D.dual a) i * P.qin a)) * Duality.cup K (L a).V * P.eout) := by
  change P.tri.p a c D.unit r *
    (((P.qin a)ᵀ * ((P.atWord u).u (D.dual a) i)ᵀ) ⊗ₖ (P.atWord u).p c j) *
    Duality.cup K (X u).V * P.eout = _
  rw [Matrix.mul_assoc _ _ P.eout,Matrix.mul_assoc _ _ (Duality.cup K (X u).V * P.eout),
    ← Matrix.mul_assoc _ _ P.eout,cup_pair,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.transpose_transpose,← Matrix.mul_assoc ((P.atWord u).p c j)]

theorem cup_off (u : W S) (a c : S)
    (i : (copies D F u).I (D.dual a)) (j : (copies D F u).I c)
    (r : Fin (F.n (a,c,D.unit)))
    (hz : (P.atWord u).p c j * (P.atWord u).u (D.dual a) i = 0) :
    (P.atWord .unit).part (P.atWord (u.dual.tensor u)) (Duality.cup K (X u).V) D.unit ⟨a,c,i,j,r⟩ ⟨rfl⟩ = 0 := by
  rw [P.cup_part,hz,Matrix.zero_mul,kronecker_zero,Matrix.zero_mul,Matrix.zero_mul,Matrix.mul_zero]

theorem Displays.cup_on {P : Setup hb hs L D F} {x : D.Entry F → K} (h : P.Displays x)
    (u : W S) (a : S) (i : (copies D F u).I (D.dual a))
    (r : Fin (F.n (a,D.dual a,D.unit))) :
    (P.atWord .unit).part (P.atWord (u.dual.tensor u)) (Duality.cup K (X u).V) D.unit ⟨a,D.dual a,i,i,r⟩ ⟨rfl⟩ =
      D.inclusion F x (.cup a) r • 1 := by
  rw [P.cup_part,(P.atWord u).dual,if_pos rfl,Matrix.one_mul]
  exact h.up (.cup a) r

theorem cupLeft_part (u : W S) (a c : S)
    (i : (copies D F u).I (D.dual a)) (j : (copies D F u).I c)
    (r : Fin (F.n (c,a,D.unit))) :
    (P.atWord .unit).part (P.atWord (u.tensor u.dual)) (Duality.cup K (X u).V) D.unit ⟨c,a,j,i,r⟩ ⟨rfl⟩ =
    P.tri.p c a D.unit r *
      ((((P.atWord u).p c j * (P.atWord u).u (D.dual a) i * P.qin a) ⊗ₖ (1 : Matrix (L a).V (L a).V K)) * Duality.cup K (L a).V * P.eout) := by
  change P.tri.p c a D.unit r *
    ((P.atWord u).p c j ⊗ₖ ((P.qin a)ᵀ * ((P.atWord u).u (D.dual a) i)ᵀ)) *
    Duality.cup K (X u).V * P.eout = _
  rw [Matrix.mul_assoc _ _ P.eout,Matrix.mul_assoc _ _ (Duality.cup K (X u).V * P.eout),
    ← Matrix.mul_assoc _ _ P.eout,cup_opposite,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.transpose_transpose,← Matrix.mul_assoc ((P.atWord u).p c j)]

theorem cupLeft_off (u : W S) (a c : S)
    (i : (copies D F u).I (D.dual a)) (j : (copies D F u).I c)
    (r : Fin (F.n (c,a,D.unit)))
    (hz : (P.atWord u).p c j * (P.atWord u).u (D.dual a) i = 0) :
    (P.atWord .unit).part (P.atWord (u.tensor u.dual)) (Duality.cup K (X u).V) D.unit ⟨c,a,j,i,r⟩ ⟨rfl⟩ = 0 := by
  rw [P.cupLeft_part,hz,Matrix.zero_mul,zero_kronecker,Matrix.zero_mul,Matrix.zero_mul,Matrix.mul_zero]

theorem Displays.cupLeft_on {P : Setup hb hs L D F} {x : D.Entry F → K} (h : P.Displays x)
    (u : W S) (a : S) (i : (copies D F u).I (D.dual a))
    (r : Fin (F.n (D.dual a,a,D.unit))) :
    (P.atWord .unit).part (P.atWord (u.tensor u.dual)) (Duality.cup K (X u).V) D.unit ⟨D.dual a,a,i,i,r⟩ ⟨rfl⟩ =
      D.inclusion F x (.opposite a) r • 1 := by
  rw [P.cupLeft_part,(P.atWord u).dual,if_pos rfl,Matrix.one_mul]
  exact h.up (.opposite a) r


end Setup
end LeanK6.Tree
