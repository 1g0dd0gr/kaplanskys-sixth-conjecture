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

public import LeanK6.TensorNorms.TensorWords.Extend
public import LeanK6.TensorNorms.TensorWords.Cells
public import LeanK6.Divisibility.TensorProducts.Pairs

/-! # Naturality of structural maps under substitution by simple words -/
@[expose] public section
noncomputable section
namespace LeanK6.AllWords
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module
open LeanK6.Exhaust LeanK6.Ultra LeanK6.Orthogonal
open scoped Kronecker Matrix

set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {p : ℕ} [Fact p.Prime] {S H ι : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι}
    {b : Basis ι (Local p) H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
    {L : S → Letter.{0} t (read b)} {N : ℕ}

local notation "K" => Local p
local notation "O" => W.obj hs L hb

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.State.sumWord
open LeanK6.Simple
variable {X Y Z T : Letter.{0} t (read b)}

attribute [local implicit_reducible] Model.interpret Model.tensor Model.dual Model.sum Model.base

namespace System
variable [Fintype S] (M : System b hb hs L N) (A : Family L)
local notation "I" => Model.interpret hs A
open LeanK6.TraceBounds.External

/-- Integrality is inherited for every structural operation on general forms. -/
theorem extendRibbon (R : M.Ribbon) : (M.extend A).Ribbon hs where
  ident u := by
    refine M.transfer A (R.ident (I u).word) ?_
    rw [Matrix.one_mul,Matrix.mul_one]
  inc u i := by
    refine M.transfer A (R.inc (fun i => (I (u i)).word) i) ?_
    exact Assembly.inc_comm (fun i => (I (u i)).e) i
  proj u i := by
    refine M.transfer A (R.proj (fun i => (I (u i)).word) i) ?_
    exact Assembly.proj_comm (fun i => (I (u i)).e) i
  assoc {U V W} u v w := by
    obtain ⟨h,k⟩ := R.assoc (I u).word (I v).word (I w).word
    constructor
    · refine M.transfer A h ?_
      ext a c
      rw [mul_perm_entry,perm_mul_entry]
      exact (mul_assoc ((I u).e.f a.1 c.1.1) ((I v).e.f a.2.1 c.1.2)
        ((I w).e.f a.2.2 c.2)).symm
    · refine M.transfer A k ?_
      ext a c
      rw [mul_perm_entry,perm_mul_entry]
      exact mul_assoc ((I u).e.f a.1.1 c.1) ((I v).e.f a.1.2 c.2.1)
        ((I w).e.f a.2 c.2.2)
  lunit u := by
    obtain ⟨h,k⟩ := R.lunit (I u).word
    constructor
    · refine M.transfer A h ?_
      ext a ⟨⟨⟩,c⟩
      rw [mul_perm_entry,perm_mul_entry]
      exact (one_mul ((I u).e.f a c)).symm
    · refine M.transfer A k ?_
      ext ⟨⟨⟩,a⟩ c
      rw [mul_perm_entry,perm_mul_entry]
      exact one_mul ((I u).e.f a c)
  runit u := by
    obtain ⟨h,k⟩ := R.runit (I u).word
    constructor
    · refine M.transfer A h ?_
      ext a ⟨c,⟨⟩⟩
      rw [mul_perm_entry,perm_mul_entry]
      exact (mul_one ((I u).e.f a c)).symm
    · refine M.transfer A k ?_
      ext ⟨a,⟨⟩⟩ c
      rw [mul_perm_entry,perm_mul_entry]
      exact mul_one ((I u).e.f a c)
  dunit := by
    have e : (1 : Matrix Unit Unit K) * 1 = 1 * (1 : Matrix Unit Unit K)ᵀ := by
      rw [Matrix.transpose_one]
    have h : (1 : Matrix Unit Unit K)ᵀ * 1 = 1 * (1 : Matrix Unit Unit K) := by
      rw [Matrix.transpose_one]
    constructor
    · refine M.transfer A R.dunit.1 ?_
      exact e
    · refine M.transfer A R.dunit.2 ?_
      exact h
  reverse u v := by
    obtain ⟨h,k⟩ := R.reverse (I u).word (I v).word
    constructor
    · refine M.transfer A h ?_
      ext a c
      rw [mul_perm_entry,perm_mul_entry]
      exact mul_comm ((I v).e.g c.2 a.1) ((I u).e.g c.1 a.2)
    · refine M.transfer A k ?_
      ext a c
      rw [mul_perm_entry,perm_mul_entry]
      exact mul_comm ((I u).e.g c.2 a.1) ((I v).e.g c.1 a.2)
  pivot u := by
    obtain ⟨h,k⟩ := R.pivot (I u).word
    constructor
    · refine M.transfer A h ?_
      rw [Matrix.one_mul,Matrix.mul_one]
      rfl
    · refine M.transfer A k ?_
      rw [Matrix.one_mul,Matrix.mul_one]
      rfl
  braid u v := by
    refine M.transfer A (R.braid (I u).word (I v).word) ?_
    exact natural_two (I u).e.f (I v).e.f (I u).e.hf.2 (I v).e.hf.1
  unbraid u v := by
    refine M.transfer A (R.unbraid (I u).word (I v).word) ?_
    exact inverse_natural (read_reverse b hb hs)
      (I u).e.f (I v).e.f (I u).e.hf.2 (I v).e.hf.1
  cup {U} u := by
    refine M.transfer A (R.cup (I u).word) ?_
    change ((I u).e.gᵀ ⊗ₖ (I u).e.f) * Duality.cup K U.V =
      Duality.cup K (O (I u).word).V * (1 : Matrix Unit Unit K)
    rw [cupL,(I u).e.fg,Matrix.transpose_one,pairing_one,Matrix.mul_one,Duality.cup]
  cupLeft {U} u := by
    refine M.transfer A (R.cupLeft (I u).word) ?_
    change ((I u).e.f ⊗ₖ (I u).e.gᵀ) * Duality.cup K U.V =
      Duality.cup K (O (I u).word).V * (1 : Matrix Unit Unit K)
    rw [cupR,(I u).e.fg,pairing_one,Matrix.mul_one,Duality.cup]
  capLeft {U} u := by
    refine M.transfer A (R.capLeft (I u).word) ?_
    change (1 : Matrix Unit Unit K) * Duality.cap K U.V =
      Duality.cap K (O (I u).word).V * ((I u).e.gᵀ ⊗ₖ (I u).e.f)
    rw [capL,(I u).e.gf,pairing_one,Matrix.one_mul]
  cap {U} u := by
    refine M.transfer A (R.cap (I u).word) ?_
    change (1 : Matrix Unit Unit K) * Duality.cap K U.V =
      Duality.cap K (O (I u).word).V * ((I u).e.f ⊗ₖ (I u).e.gᵀ)
    rw [capR,(I u).e.gf,Matrix.transpose_one,pairing_one,Matrix.one_mul]

end System
end LeanK6.AllWords
