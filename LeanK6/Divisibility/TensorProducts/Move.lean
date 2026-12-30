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

public import LeanK6.Divisibility.TensorProducts.Columns
public import LeanK6.Divisibility.TensorProducts.Twist
public import LeanK6.Divisibility.TensorProducts.Allows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # The crossing of box products, including the reversed leg. -/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 290000
set_option maxRecDepth 5500
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  (be : Basis (ι × ι) (Local p) HE) (hbe : Fits be (times t t))
  {he : read be = grid (read b) (cop (read b))}


local notation "K" => Local p

namespace Tile

def over (X Y : Tile b hb) : Matrix (Y.join X).V (X.join Y).V K :=
  cross X.L.A Y.L.R ⊗ₖ inverseCross X.R.A Y.R.R (antipode (read b))

def under (X Y : Tile b hb) : Matrix (X.join Y).V (Y.join X).V K :=
  inverseCross X.L.A Y.L.R (antipode (read b)) ⊗ₖ cross X.R.A Y.R.R

theorem over_under (hs : Function.Involutive (HopfAlgebra.antipode K (A := H))) (X Y : Tile b hb) :
    X.over Y * X.under Y = 1 := by
  unfold over under
  rw [← Matrix.mul_kronecker_mul,inverse_right _ _ (read_reverse b hb hs),
    inverse_left _ _ (read_reverse b hb hs),Matrix.one_kronecker_one]
theorem flipped_sum (X Y : Tile b hb)
    (a c : X.R.V) (d e : Y.R.V) :
    ∑ i, flipA (read b) X.R.A.mat i a c * Y.R.R.mat i d e =
      inverseCross X.R.A Y.R.R (antipode (read b)) (a,d) (e,c) := by
  simp only [flipA,inverseCross,rev,swapped,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

abbrev overM (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (he : read be = grid (read b) (cop (read b))) (X Y : Tile b hb) :
    Matrix ((Y.join X).out hs he).V ((X.join Y).out hs he).V K := X.over Y

abbrev underM (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (he : read be = grid (read b) (cop (read b))) (X Y : Tile b hb) :
    Matrix ((X.join Y).out hs he).V ((Y.join X).out hs he).V K := X.under Y

def BraidRule (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (he : read be = grid (read b) (cop (read b))) : Prop :=
  ∀ X Y : Tile b hb, cross (X.out hs he).A (Y.out hs he).R * perm K (Tile.axis hs he X Y).symm =
    perm K (Tile.axis hs he Y X).symm * overM be hs he X Y

theorem over_move (X Y : Tile b hb) :
    cross (X.out hs he).A (Y.out hs he).R * perm K (Tile.axis hs he X Y).symm =
    perm K (Tile.axis hs he Y X).symm * overM be hs he X Y := by
  ext z w
  rw [mul_perm_entry,perm_mul_entry]
  change (∑ i : ι × ι, (X.L.A.mat i.1 z.2.1 w.1.1 * flipA (read b) X.R.A.mat i.2 z.2.2 w.2.2) *
    (Y.L.R.mat i.1 z.1.1 w.1.2 * Y.R.R.mat i.2 z.1.2 w.2.1)) =
    ((∑ i, X.L.A.mat i z.2.1 w.1.1 * Y.L.R.mat i z.1.1 w.1.2) *
      inverseCross X.R.A Y.R.R (antipode (read b)) (z.2.2,z.1.2) (w.2.1,w.2.2))
  rw [← flipped_sum X Y,sum_prod]
  exact Finset.sum_congr rfl (fun _ _ => mul_mul_mul_comm _ _ _ _)

include hbe in
theorem under_move (hse : Function.Involutive (HopfAlgebra.antipode K (A := HE))) (X Y : Tile b hb)
    (move : BraidRule (hb:=hb) be hs he := over_move be) :
    inverseCross (X.out hs he).A (Y.out hs he).R (antipode (read be)) *
        perm K (Tile.axis hs he Y X).symm =
    perm K (Tile.axis hs he X Y).symm * underM be hs he X Y := by
  have h := congrArg (fun M => inverseCross (X.out hs he).A (Y.out hs he).R (antipode (read be)) *
    M * underM be hs he X Y) (move X Y)
  rw [← Matrix.mul_assoc,inverse_left _ _ (read_reverse be hbe hse),Matrix.one_mul,
    Matrix.mul_assoc _ _ (underM be hs he X Y),Matrix.mul_assoc _ _ (underM be hs he X Y),show overM be hs he X Y * underM be hs he X Y = 1 from over_under hs X Y,Matrix.mul_one] at h
  exact h.symm

end Tile
end LeanK6.TraceBounds.External
