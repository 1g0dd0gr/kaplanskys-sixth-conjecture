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

public import LeanK6.InvariantTensors.StructureConstants.Move
public import LeanK6.InvariantTensors.StructureConstants.Encode

/-! # Reading off structural entries by composing tree maps -/
@[expose] public section
noncomputable section
namespace LeanK6.Structure
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Fusion Matrix

variable {S k : Type} [Fintype S] [DecidableEq S] [Field k]
    (D : Shape S) (F : Rules S) (V : S → Type) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

abbrev Input (l : Label S) := V l.2.2
abbrev Output (l : Label S) := V l.1 × V l.2.1

/-- Concrete arrows independent of the trivalent bases. -/
structure Tags (k : Type) where
  over : ∀ a c, Matrix (V c × V a) (V a × V c) k
  under : ∀ a c, Matrix (V a × V c) (V c × V a) k
  up : ∀ m, Matrix (Output V (D.label m)) (Input V (D.label m)) k
  down : ∀ m, Matrix (Input V (D.label m)) (Output V (D.label m)) k

variable {D F V}

abbrev U (T : Trivalent F V k) (l : Label S) := T.u l.1 l.2.1 l.2.2
abbrev P (T : Trivalent F V k) (l : Label S) := T.p l.1 l.2.1 l.2.2

structure Display (A : Tags D V k) (T : Trivalent F V k) (x : D.Entry F → k) : Prop where
  assoc : T.Fits (D.assoc F x)
  over : ∀ a c d i j, T.p c a d i * (A.over a c * T.u a c d j) =
    D.crossing F x a c d i j • 1
  under : ∀ a c d i j, T.p a c d i * (A.under a c * T.u c a d j) =
    D.uncrossing F x a c d i j • 1
  up : ∀ m i, P T (D.label m) i * A.up m = D.inclusion F x m i • 1
  down : ∀ m i, A.down m * U T (D.label m) i = D.projection F x m i • 1

variable {A : Tags D V k} {T : Trivalent F V k} {x : D.Entry F → k}

theorem Display.forward (h : Display A T x) (a b c d : S) (j : F.Right a b c d)
    (i : F.Left a b c d) : T.P a b c d j * T.L a b c d i = (D.assoc F x).m a b c d j i • 1 := by
  rw [h.assoc.left,Matrix.mul_sum]
  simp only [Matrix.mul_smul,T.Rdual,smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true]

theorem Display.move (h : Display A T x) (g : GaugeIndex F.n → k) (hg : IsGauge F.n g) :
    Display A (T.rebase g hg) (transformed F.n D.src D.tgt x g) := by
  constructor
  · exact D.fits_move F T x h.assoc g hg
  · intro a c d i j
    rw [D.crossing_move]
    have he := rows_cols (mats F.n g true (c,a,d)) (mats F.n g false (a,c,d))
      (T.p c a d) (fun j => A.over a c * T.u a c d j) (D.crossing F x a c d)
      (h.over a c d) i j
    simp only [Trivalent.rebase,cols,Matrix.mul_sum,Matrix.mul_smul] at he ⊢
    exact he
  · intro a c d i j
    rw [D.uncrossing_move]
    have he := rows_cols (mats F.n g true (a,c,d)) (mats F.n g false (c,a,d))
      (T.p a c d) (fun j => A.under a c * T.u c a d j) (D.uncrossing F x a c d)
      (h.under a c d) i j
    simp only [Trivalent.rebase,cols,Matrix.mul_sum,Matrix.mul_smul] at he ⊢
    exact he
  · intro m i
    rw [D.inclusion_move]
    change rows (mats F.n g true (D.label m)) (P T (D.label m)) i * A.up m = _
    simp only [rows,Matrix.sum_mul,Matrix.smul_mul,h.up,smul_smul,Finset.sum_smul]
  · intro m i
    rw [D.projection_move]
    change A.down m * cols (mats F.n g false (D.label m)) (U T (D.label m)) i = _
    simp only [cols,Matrix.mul_sum,Matrix.mul_smul,h.down,smul_smul,Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

end LeanK6.Structure
