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

public import LeanK6.TensorNorms.TensorTrees.Contraction
public import LeanK6.TensorNorms.TensorTrees.Pairing

/-! # Pivotal identification and dual of the unit -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module Matrix
open LeanK6.Simple LeanK6.Exhaust LeanK6.Structure LeanK6.Rigidity LeanK6.Ultra LeanK6.Tower
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra copies Copies.product Copies.singleton Copies.family Copies.flip Copies.together
set_option maxHeartbeats 85000
set_option Elab.async false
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


theorem pivot (u : W S) :
    R.Rel u u.dual.dual (fun _ => (1 : Matrix (X u).V (X u).V k)) (1 : Matrix (Y u).V (Y u).V K) := by
  have hh := R.contract (u := u.dual.dual) (v := u.dual) (w := u)
    (f := fun _ => Duality.cup k (X u).V) (f' := Duality.cup K (Y u).V)
    (g := fun _ => Duality.cap k (X u).V) (g' := Duality.cap K (Y u).V)
    (R.cup u.dual) (R.capLeft u)
  rw [← slide_pivot k (X u).V, ← slide_pivot K (Y u).V]
  exact hh

theorem pivotInv (u : W S) :
    R.Rel u.dual.dual u (fun _ => (1 : Matrix (X u).V (X u).V k)) (1 : Matrix (Y u).V (Y u).V K) := by
  have hh := R.contract (u := u) (v := u.dual) (w := u.dual.dual)
    (f := fun _ => Duality.cup k (X u).V) (f' := Duality.cup K (Y u).V)
    (g := fun _ => Duality.cap k (X u).V) (g' := Duality.cap K (Y u).V)
    (R.cupLeft u) (R.cap u.dual)
  simpa only [slide_pivot] using hh

theorem dunit :
    R.Rel (.dual .unit) .unit (fun _ => (1 : Matrix Unit Unit k)) (1 : Matrix Unit Unit K) := by
  have hh := R.contract (u := .unit) (v := .unit) (w := .dual .unit) (R.lunitInv .unit)
    (R.cap .unit)
  rw [← slide_unit k, ← slide_unit K]
  exact hh

theorem dunitInv :
    R.Rel .unit (.dual .unit) (fun _ => (1 : Matrix Unit Unit k)) (1 : Matrix Unit Unit K) := by
  have hh := R.contract (u := .dual .unit) (v := .unit) (w := .unit) (R.cup .unit)
    (R.lunit .unit)
  rw [← slide_unit_inv k, ← slide_unit_inv K]
  exact hh

end Bridge
end LeanK6.Tree
