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

public import LeanK6.InvariantTensors.TensorLattice.Words.Permutations
public import LeanK6.TensorNorms.TensorTrees.Contract

@[expose] public section

noncomputable section
namespace LeanK6.Divisibility.SimpleWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust Module Matrix Filter
open LeanK6.IntegralTensors.Orbit LeanK6.Simple
open LeanK6.Flag.TensorSlots LeanK6.TraceBounds.External
open scoped Kronecker

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] (T : Data b hb hs S)

local notation "k" => PadicAlgCl p


open TensorLattice (mem_lattice)
local notation "O" => integers p

variable (N : ℕ)

def FreeOrZero (hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H)))
    {U V : Letter.{0} t (read b)} (u : Form b hb U) (v : Form b hb V)
    (a : Matrix V.V U.V k) : Prop := a = 0 ∨ Free hs u v a

theorem cup (u : W S) : Supports T N .unit (u.dual.tensor u)
    (Duality.cup k (T.X u).V) := by
  apply by_blocks T N .unit (u.dual.tensor u) (.cup (T.frame u))
  rintro _ ⟨i,j⟩
  change FreeOrZero hs (T.frame .unit) (T.frame (((blocks T u).word i).dual.tensor ((blocks T u).word j)))
    ((((blocks T u).inc i)ᵀ ⊗ₖ (blocks T u).proj j) * Duality.cup k (T.X u).V * (1 : Matrix Unit Unit k))
  rw [Matrix.mul_one,Tree.cup_pair ((blocks T u).inc i)ᵀ ((blocks T u).proj j),
    Matrix.transpose_transpose]
  by_cases h : j = i
  · subst j
    rw [Blocks.same,one_kronecker_one,Matrix.one_mul]
    exact .inr (.cup (T.frame ((blocks T u).word i)))
  rw [Blocks.off (blocks T u) _ _ h,kronecker_zero,Matrix.zero_mul]
  exact .inl rfl

theorem cupLeft (u : W S) : Supports T N .unit (u.tensor u.dual)
    (Duality.cup k (T.X u).V) := by
  apply by_blocks T N .unit (u.tensor u.dual) (.cupLeft (T.frame u))
  rintro _ ⟨j,i⟩
  change FreeOrZero hs (T.frame .unit) (T.frame (((blocks T u).word j).tensor ((blocks T u).word i).dual))
    (((blocks T u).proj j ⊗ₖ ((blocks T u).inc i)ᵀ) * Duality.cup k (T.X u).V * (1 : Matrix Unit Unit k))
  rw [Matrix.mul_one,Tree.cup_opposite ((blocks T u).inc i)ᵀ ((blocks T u).proj j),
    Matrix.transpose_transpose]
  by_cases h : j = i
  · subst j
    rw [Blocks.same,one_kronecker_one,Matrix.one_mul]
    exact .inr (.cupLeft (T.frame ((blocks T u).word i)))
  rw [Blocks.off (blocks T u) _ _ h,zero_kronecker,Matrix.zero_mul]
  exact .inl rfl

theorem capLeft (u : W S) : Supports T N (u.dual.tensor u) .unit
    (Duality.cap k (T.X u).V) := by
  apply by_blocks T N (u.dual.tensor u) .unit (.capLeft (T.frame u))
  rintro ⟨i,j⟩ _
  change FreeOrZero hs (T.frame (((blocks T u).word i).dual.tensor ((blocks T u).word j))) (T.frame .unit)
    ((1 : Matrix Unit Unit k) * Duality.cap k (T.X u).V * (((blocks T u).proj i)ᵀ ⊗ₖ (blocks T u).inc j))
  rw [Matrix.one_mul,Tree.cap_pair ((blocks T u).proj i)ᵀ ((blocks T u).inc j),
    Matrix.transpose_transpose]
  by_cases h : i = j
  · subst j
    rw [Blocks.same,one_kronecker_one,Matrix.mul_one]
    exact .inr (.capLeft (T.frame ((blocks T u).word i)))
  rw [Blocks.off (blocks T u) _ _ h,kronecker_zero,Matrix.mul_zero]
  exact .inl rfl

theorem cap (u : W S) : Supports T N (u.tensor u.dual) .unit
    (Duality.cap k (T.X u).V) := by
  apply by_blocks T N (u.tensor u.dual) .unit (.cap (T.frame u))
  rintro ⟨j,i⟩ _
  change FreeOrZero hs (T.frame (((blocks T u).word j).tensor ((blocks T u).word i).dual)) (T.frame .unit)
    ((1 : Matrix Unit Unit k) * Duality.cap k (T.X u).V * ((blocks T u).inc j ⊗ₖ ((blocks T u).proj i)ᵀ))
  rw [Matrix.one_mul,Tree.cap_opposite ((blocks T u).proj i)ᵀ ((blocks T u).inc j),
    Matrix.transpose_transpose]
  by_cases h : i = j
  · subst j
    rw [Blocks.same,one_kronecker_one,Matrix.mul_one]
    exact .inr (.cap (T.frame ((blocks T u).word i)))
  rw [Blocks.off (blocks T u) _ _ h,zero_kronecker,Matrix.mul_zero]
  exact .inl rfl

end LeanK6.Divisibility.SimpleWords
