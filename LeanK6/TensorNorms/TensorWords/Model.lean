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

public import LeanK6.TensorNorms.TensorWords.Assembly
public import LeanK6.TensorNorms.TensorWords.System
public import LeanK6.TensorNorms.SimpleObjects.Dual

/-! # Substitution of simple words for general atoms -/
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


/-- An explicit identification with a word in the simple objects. -/
structure Model (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (L : S → Letter.{0} t (read b)) (X : Letter.{0} t (read b)) where
  word : W S
  e : Iso X (W.obj hs L hb word)

namespace Model

def base (u : W S) : Model hb hs L (O u) := ⟨u,Iso.refl _⟩

def tensor (u : Model hb hs L X) (v : Model hb hs L Y) :
    Model hb hs L (Simple.tensor b hb X Y) where
  word := u.word.tensor v.word
  e :=
    { f := u.e.f ⊗ₖ v.e.f
      g := u.e.g ⊗ₖ v.e.g
      hf := Maps.tensor b hb u.e.hf v.e.hf
      hg := Maps.tensor b hb u.e.hg v.e.hg
      fg := by rw [← Matrix.mul_kronecker_mul,u.e.fg,v.e.fg,Matrix.one_kronecker_one]
      gf := by rw [← Matrix.mul_kronecker_mul,u.e.gf,v.e.gf,Matrix.one_kronecker_one] }

def dual (u : Model hb hs L X) : Model hb hs L (Simple.dual b hb hs X) where
  word := u.word.dual
  e :=
    { f := u.e.gᵀ
      g := u.e.fᵀ
      hf := transpose_maps b hb hs u.e.hg
      hg := transpose_maps b hb hs u.e.hf
      fg := by rw [← Matrix.transpose_mul,u.e.fg,Matrix.transpose_one]
      gf := by rw [← Matrix.transpose_mul,u.e.gf,Matrix.transpose_one] }

def sum {n : ℕ} {U : Fin n → Letter.{0} t (read b)} (u : ∀ i, Model hb hs L (U i)) :
    Model hb hs L (LeanK6.Flag.TensorSlots.State.sumWord U) where
  word := .sum (fun i => (u i).word)
  e := (Assembly.reindex (fun i => (u i).e)).iso

variable [Fintype S] (A : Family L)

/-- Choose an enumeration of the simple summands provided by the splitting. -/
def split (A : Family L) (X : Letter.{0} t (read b)) : Model hb hs L X :=
  let D := Classical.choice (A.split X)
  let e := (Fintype.equivFin (Σ a, Fin (D.n a))).symm
  ⟨.sum fun i => .atom (e i).1, (Assembly.atoms A D e).iso⟩

/-- Already chosen simple objects retain their original labels and bases. -/
def atom (A : Family L) (X : Letter.{0} t (read b)) : Model hb hs L X := by
  classical
  exact if h : ∃ a, L a = X then
      h.choose_spec ▸ (base (hb := hb) (hs := hs) (L := L) (.atom h.choose) : Model hb hs L (L h.choose))
    else split A X

/-- Extend the chosen identification of each atom by the specified word operations.
For a dual we use the transpose of the inverse identification. -/
def interpret (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (A : Family L) : {X : Letter.{0} t (read b)} → Form b hb X → Model hb hs L X
  | _, .atom X => atom A X
  | _, .box X _ _ => atom A X
  | _, .unit => base .unit
  | _, .tensor u v => tensor (interpret hs A u) (interpret hs A v)
  | _, .dual _ u => dual (interpret hs A u)
  | _, .sum u => sum fun i => interpret hs A (u i)

end Model
end LeanK6.AllWords
