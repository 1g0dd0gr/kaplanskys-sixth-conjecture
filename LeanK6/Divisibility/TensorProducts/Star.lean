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

public import LeanK6.Divisibility.TensorProducts.Atom
public import LeanK6.Divisibility.TensorProducts.Twist
public import LeanK6.Divisibility.TensorProducts.Allows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Exterior cover of the unit. -/
noncomputable section
namespace LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  (be : Basis (ι × ι) (Local p) HE) (hbe : Fits be (times t t))
  {he : read be = grid (read b) (cop (read b))}


def Tile.star (b : Basis ι (Local p) H) (hb : Fits b t) : Tile b hb :=
  ⟨_,_,.unit,.unit⟩

omit [DecidableEq ι] in
theorem unit_flip (b : Basis ι (Local p) H) (hb : Fits b t) (i : ι) :
    flipA (read b) (fun j => (t.unitCoeff j : (Local p)) • (1 : Matrix Unit Unit (Local p))) i =
      (t.unitCoeff i : (Local p)) • (1 : Matrix Unit Unit (Local p)) := by
  simp only [flipA,smul_smul,← Finset.sum_smul]
  congr 1
  let S := HopfAlgebra.antipode (Local p) (A:=H)
  have e := congrArg (fun z => b.coord i (S z)) (b.sum_repr (1:H))
  change b.coord i (S (∑ j, b.coord j (1:H) • b j)) = b.coord i (S 1) at e
  simp only [S,map_sum,map_smul,smul_eq_mul,hb.1,HopfAlgebra.antipode_one] at e
  exact Eq.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _) e

theorem Tile.star_mem (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (he : read be = grid (read b) (cop (read b))) :
    perm (Local p) unitPair ∈ Maps ((Tile.star b hb).out hs he)
      (Letter.empty be hbe (read_valid be hbe)) := by
  refine maps_perm (U:=(Tile.star b hb).out hs he) (V:=Letter.empty be hbe (read_valid be hbe))
    unitPair ?_ ?_
  · rintro ⟨i,j⟩
    change ((counit (read b) i • (1 : Matrix Unit Unit (Local p))) ⊗ₖ
      (counit (read b) j • (1 : Matrix Unit Unit (Local p)))) =
      (counit (read be) (i,j) • (1 : Matrix Unit Unit (Local p))).submatrix unitPair unitPair
    rw [he]
    ext ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
    simp [counit,grid,cop]
  · rintro ⟨i,j⟩
    change (((t.unitCoeff i : (Local p)) • (1 : Matrix Unit Unit (Local p))) ⊗ₖ
      (flipA (read b) (fun g => (t.unitCoeff g : (Local p)) • (1 : Matrix Unit Unit (Local p))) j)) =
      (((times t t).unitCoeff (i,j) : (Local p)) • (1 : Matrix Unit Unit (Local p))).submatrix unitPair unitPair
    rw [unit_flip b hb]
    ext ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
    simp [times]

def Cover.star (hb : Fits b t)
    (hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H)))
    (he : read be = grid (read b) (cop (read b))) :
    Cover hb hs he (Letter.empty be hbe (read_valid be hbe)) :=
  one (Tile.star b hb) (perm (Local p) unitPair) (perm (Local p) unitPair.symm)
    (Tile.star_mem be hbe hs he) (perm_inverse _ _) (perm_cancel _ _)

end LeanK6.TraceBounds.External
