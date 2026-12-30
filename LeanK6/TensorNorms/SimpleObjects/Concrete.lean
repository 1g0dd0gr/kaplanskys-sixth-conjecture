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

public import LeanK6.TensorNorms.SimpleObjects.Unit
public import LeanK6.Algebra.Double.Split
public import LeanK6.Algebra.Splittings.Intertwiner

/-! # Simple central letters from the common split double -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.TraceBounds LeanK6.TraceBounds.Center LeanK6.LocalBridge

variable {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι} {x : Slot ι → K}
    {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
    (G : Generators t x (matrixTable d)) {z : Slot (BlockIx d) → K}

def block (i : Fin n) : Letter.{0} t x where
  V := Fin (d i)
  R := G.action (Split.scalarUnit K d i)
  A := G.coaction (Split.scalarUnit K d i)
  compatible := G.compatible _

theorem blocks (hG : Block.Realizes.{0} G z) : Family (block G) where
  pos i := ⟨(0 : Fin (d i))⟩
  schur i f hf := ⟨_,Split.schur ((hG.maps (Split.scalarUnit K d i)
    (Split.scalarUnit K d i) f).mpr hf)⟩
  off i j hij f hf := Split.schur_off hij ((hG.maps _ _ _).mpr hf)
  split X := by
    obtain ⟨R,hr,ha⟩ := hG.objects X.R X.A X.compatible
    let D := fun i => cut _ (R.pieces.idem i)
    refine ⟨⟨fun i => (D i).rank,fun i j => col R D ⟨i,j⟩,fun i j => row R D ⟨i,j⟩,
      ?_,?_,row_col R D,?_⟩⟩
    · intro i j
      have he := (hG.maps (Split.scalarUnit K d i) R _).mp (Split.col_mem R D ⟨i,j⟩)
      rw [hr,ha] at he
      exact he
    · intro i j
      have he := (hG.maps R (Split.scalarUnit K d i) _).mp (Split.row_mem R D ⟨i,j⟩)
      rw [hr,ha] at he
      exact he
    · simpa only [Fintype.sum_sigma] using! total R D

theorem central_simples [CharZero K] [IsAlgClosed K]
    {H : Type} [Ring H] [HopfAlgebra K H] (b : Basis ι K H) (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode K (A := H))) :
    ∃ (n : ℕ) (L : Fin n → Letter.{0} t (read b)) (e : Fin n),
      Family L ∧ L e = Letter.empty b hb (read_valid b hb) := by
  obtain ⟨n,d,hd,E,z,h⟩ := Block.split.{0} b hb hs
  letI : Unique (Letter.empty b hb (read_valid b hb)).V := inferInstanceAs (Unique Unit)
  exact ⟨n,(blocks _ h).unit (Letter.empty b hb (read_valid b hb))⟩

end LeanK6.Simple
