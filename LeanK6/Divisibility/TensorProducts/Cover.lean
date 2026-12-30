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

public import LeanK6.Divisibility.TensorProducts.Maps
public import LeanK6.Divisibility.TensorProducts.PiGap
public import LeanK6.Divisibility.TensorProducts.ProjectiveGap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# Block expansion and trace identity in sum charts of exterior pairs
-/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open scoped TensorProduct Kronecker
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500
variable {K H ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra K H] {b : Basis ι K H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
  {y : Slot (ι × ι) → K} {he : y = grid (read b) (cop (read b))}

structure Tile (b : Basis ι K H) (hb : Fits b t) where
  L : Letter.{0} t (read b)
  R : Letter.{0} t (read b)
  l : Form b hb L
  r : Form b hb R

def Tile.out (A : Tile b hb) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (he : y = grid (read b) (cop (read b))) : Letter.{0} (times t t) y :=
  exterior b hb hs he A.L A.R

abbrev Tile.V (A : Tile b hb) := A.L.V × A.R.V

structure Cover (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (he : y = grid (read b) (cop (read b))) (U : Letter.{0} (times t t) y) where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  tile : I → Tile b hb
  inc : ∀ i, Matrix U.V ((tile i).out hs he).V K
  proj : ∀ i, Matrix ((tile i).out hs he).V U.V K
  inc_mem : ∀ i, inc i ∈ Maps ((tile i).out hs he) U
  proj_mem : ∀ i, proj i ∈ Maps U ((tile i).out hs he)
  split : ∀ i, proj i * inc i = 1
  off : ∀ i j, i ≠ j → proj i * inc j = 0
  total : ∑ i, inc i * proj i = 1

attribute [instance] Cover.fin Cover.dec

variable {U V W : Letter.{0} (times t t) y}
  (S : Cover hb hs he U) (T : Cover hb hs he V) (Z : Cover hb hs he W)

namespace Cover
abbrev Port (i : S.I) := (S.tile i).out hs he
abbrev UnitBlock (a : S.I × T.I) := Maps (S.Port a.1) (T.Port a.2)
abbrev Blocks := ∀ a : S.I × T.I, S.UnitBlock T a

def entry (f : Maps U V) (i : S.I) (j : T.I) : Maps (S.Port i) (T.Port j) :=
  ⟨T.proj j * f.val * S.inc i,Maps.comp (Maps.comp (T.proj_mem j) f.property) (S.inc_mem i)⟩

def blocks : Maps U V →ₗ[K] S.Blocks T where
  toFun f a := S.entry T f a.1 a.2
  map_add' f g := by
    funext a; apply Subtype.ext
    exact (by change T.proj a.2 * (f.val + g.val) * S.inc a.1 = _; rw [Matrix.mul_add,Matrix.add_mul]; rfl)
  map_smul' k f := by
    funext a; apply Subtype.ext
    exact (by change T.proj a.2 * (k • f.val) * S.inc a.1 = _; rw [Matrix.mul_smul,Matrix.smul_mul]; rfl)

def fromBlocks (w : S.Blocks T) : Maps U V :=
  ⟨∑ i, ∑ j, T.inc j * (w (i,j)).val * S.proj i,
    (Maps U V).sum_mem (fun i _ => (Maps U V).sum_mem fun j _ =>
      Maps.comp (Maps.comp (T.inc_mem j) (w (i,j)).property) (S.proj_mem i))⟩

theorem unfold_blocks (w : S.Blocks T) :
    S.blocks T (S.fromBlocks T w) = w := by
  funext ⟨i,j⟩
  apply Subtype.ext
  change T.proj j * (∑ i', ∑ j', T.inc j' * (w (i',j')).val * S.proj i') * S.inc i = _
  simp only [Matrix.mul_sum,Matrix.sum_mul,← Matrix.mul_assoc]
  rw [Fintype.sum_eq_single i,Fintype.sum_eq_single j]
  · rw [T.split,Matrix.one_mul,Matrix.mul_assoc,S.split,Matrix.mul_one]
  · intro j' hj
    rw [T.off j j' (Ne.symm hj),Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul]
  · intro i' hi
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [Matrix.mul_assoc,S.off i' i hi,Matrix.mul_zero]

theorem fold_blocks (f : Maps U V) : S.fromBlocks T (S.blocks T f) = f := by
  apply Subtype.ext
  change (∑ i, ∑ j, T.inc j * (T.proj j * f.val * S.inc i) * S.proj i) = f.val
  simp only [← Matrix.mul_assoc,← Matrix.sum_mul,T.total,Matrix.one_mul]
  simp only [Matrix.mul_assoc,← Matrix.mul_sum,S.total,Matrix.mul_one]

def chart : Maps U V ≃ₗ[K] S.Blocks T where
  __ := S.blocks T
  invFun := S.fromBlocks T
  left_inv := S.fold_blocks T
  right_inv := S.unfold_blocks T

theorem entry_comp (f : Maps U V) (g : Maps V W) (i : S.I) (k : Z.I) :
    (S.entry Z ⟨g.val * f.val,Maps.comp g.property f.property⟩ i k).val =
    ∑ j, (T.entry Z g j k).val * (S.entry T f i j).val := by
  change Z.proj k * (g.val * f.val) * S.inc i =
    ∑ j, Z.proj k * g.val * T.inc j * (T.proj j * f.val * S.inc i)
  simp only [← Matrix.mul_assoc,← Matrix.sum_mul]
  rw [show (∑ j, Z.proj k * g.val * T.inc j * T.proj j) = Z.proj k * g.val by
    simp only [Matrix.mul_assoc,← Matrix.mul_sum,T.total,Matrix.mul_one]]

theorem trace_blocks (f : Maps U V) (g : Maps V U) :
    Matrix.trace (g.val * f.val) =
      ∑ a : S.I × T.I, Matrix.trace ((T.entry S g a.2 a.1).val * (S.entry T f a.1 a.2).val) := by
  have h (i : S.I) :
      Matrix.trace (S.inc i * S.proj i * (g.val * f.val)) =
      ∑ j, Matrix.trace ((T.entry S g j i).val * (S.entry T f i j).val) := by
    rw [← Matrix.trace_sum,← entry_comp S T S f g i i,Matrix.mul_assoc,
      Matrix.trace_mul_comm]
    rfl
  conv_lhs => rw [← Matrix.one_mul (g.val * f.val),← S.total,Matrix.sum_mul,Matrix.trace_sum]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => h i

end Cover
end LeanK6.TraceBounds.External
