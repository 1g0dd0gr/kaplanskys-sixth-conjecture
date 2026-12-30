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

public import LeanK6.TensorNorms.FiniteSubsets.Bundle

/-! # Pulling back the coordinate lattices by a gauge -/
@[expose] public section
noncomputable section
namespace LeanK6.Exhaust
open Module Matrix

variable {m : ℕ} {K X : Type} [Field K] [AddCommGroup X] [Module K X]
    (A : Basis (Fin m) K X) (g : Change m K)

def changed : Basis (Fin m) K X :=
  Basis.ofEquivFun (A.equivFun.trans g.equiv)

theorem changed_repr (x : X) (i : Fin m) :
    (changed A g).repr x i = ∑ j, g.mat true i j * A.repr x j := by
  rw [changed,Basis.ofEquivFun_repr_apply,LinearEquiv.trans_apply,Basis.equivFun_apply]
  rfl

theorem changed_coord (i : Fin m) :
    (changed A g).coord i = ∑ j, g.mat true i j • A.coord j := by
  ext x
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    Basis.coord_apply,changed_repr]

theorem changed_apply (i : Fin m) :
    changed A g i = ∑ j, g.mat false j i • A j := by
  rw [changed,Basis.coe_ofEquivFun]
  change A.equivFun.symm (g.equiv.symm (Pi.single i 1)) = _
  rw [
    Basis.equivFun_symm_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ((g.mat false) *ᵥ Pi.single i 1) j • A j = _
  rw [Matrix.mulVec_single_one]
  rfl

theorem repr_changed (i j : Fin m) :
    A.repr (changed A g i) j = g.mat false j i := by
  simp [changed_apply,Finsupp.single_apply]

end LeanK6.Exhaust
