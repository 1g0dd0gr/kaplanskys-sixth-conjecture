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

public import LeanK6.TensorNorms.TensorTrees.Bridge
public import LeanK6.TensorNorms.TensorTrees.Expansion

/-! # Column and row tests for natural structural maps -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module Matrix
open LeanK6.Simple LeanK6.Exhaust LeanK6.Structure LeanK6.Rigidity LeanK6.Ultra LeanK6.Tower
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra copies Copies.product Copies.singleton Copies.family Copies.flip Copies.together
set_option maxHeartbeats 180000
set_option maxRecDepth 4500

variable {p : ℕ} [Fact p.Prime] {S H J ι : Type}
    [Ring H] [HopfAlgebra (PadicAlgCl p) H] [Ring J] [HopfAlgebra (Local p) J]
    [Fintype ι] [DecidableEq ι] {t : Table ι} [Fintype S] [DecidableEq S]
    {b : Basis ι (PadicAlgCl p) H} {c : Basis ι (Local p) J}
    (hb : Fits b t) (hc : Fits c t)
    (hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H)))
    (hs' : Function.Involutive (HopfAlgebra.antipode (Local p) (A := J)))
    (L : S → Letter.{0} t (read b)) (L' : S → Letter.{0} t (read c))
    (D : Shape S) (F : Rules S)
local notation "k" => PadicAlgCl p
local notation "K" => Local p

namespace Bridge
variable {hb hc hs hs' L L' D F} (R : Bridge hb hc hs hs' L L' D F)
local notation "X" => W.obj hs L hb
local notation "Y" => W.obj hs' L' hc


variable {u v : W S} {a : S} {i : (copies D F v).I a} {j : (copies D F u).I a}

theorem mult_delta {A B : Type} [DecidableEq A] [DecidableEq B] (P : Prop) [Decidable P]
    {s : ℕ → k} {t : K} (h : Lim s t) :
    Block (fun n => s n • if P then (1 : Matrix A A k) else 0)
      (t • if P then (1 : Matrix B B K) else 0) := by
  by_cases he : P
  · exact Block.of_eq h (fun _ => by rw [ite_eq_left he]) (by rw [ite_eq_left he])
  · exact Block.zero (fun _ => by rw [ite_eq_right he,smul_zero]) (by rw [ite_eq_right he,smul_zero])

variable {I : Type} [Fintype I] {s : ℕ → I → PadicAlgCl p} {t' : I → Local p}

theorem column
    {f : ℕ → Matrix (X v).V (X u).V (PadicAlgCl p)}
    {g : Matrix (Y v).V (Y u).V (Local p)}
    (d : I → (copies D F v).I a)
    (hl : ∀ r, Lim (fun n => s n r) (t' r))
    (hf : ∀ n, f n * (R.start n u).u a j = ∑ r, s n r • (R.start n v).u a (d r))
    (hg : g * (R.finish u).u a j = ∑ r, t' r • (R.finish v).u a (d r)) :
    Block (fun n => (R.start n u).part (R.start n v) (f n) a i j)
      ((R.finish u).part (R.finish v) g a i j) := by
  have hh := Block.sum (fun r => mult_delta (A := (L a).V) (B := (L' a).V) (i = d r) (hl r))
  exact hh.congr
    (fun n => ((R.start n u).part_of_column (R.start n v) (i := i) d (s n) (hf n)).symm)
    ((R.finish u).part_of_column (R.finish v) (i := i) d t' hg).symm

theorem row
    {f : ℕ → Matrix (X v).V (X u).V (PadicAlgCl p)}
    {g : Matrix (Y v).V (Y u).V (Local p)}
    (d : I → (copies D F u).I a)
    (hl : ∀ r, Lim (fun n => s n r) (t' r))
    (hf : ∀ n, (R.start n v).p a i * f n = ∑ r, s n r • (R.start n u).p a (d r))
    (hg : (R.finish v).p a i * g = ∑ r, t' r • (R.finish u).p a (d r)) :
    Block (fun n => (R.start n u).part (R.start n v) (f n) a i j)
      ((R.finish u).part (R.finish v) g a i j) := by
  have hh := Block.sum (fun r => mult_delta (A := (L a).V) (B := (L' a).V) (d r = j) (hl r))
  exact hh.congr
    (fun n => ((R.start n u).part_of_row (R.start n v) (j := j) d (s n) (hf n)).symm)
    ((R.finish u).part_of_row (R.finish v) (j := j) d t' hg).symm

end Bridge
end LeanK6.Tree
