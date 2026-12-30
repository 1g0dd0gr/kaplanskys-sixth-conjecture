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

public import LeanK6.Algebra.ScalarExtension.Letters
public import LeanK6.TensorNorms.SimpleObjects.Ribbon

/-! # Tensor, unit, dual and braiding matrices under change of scalars -/
@[expose] public section
noncomputable section
namespace LeanK6.ChangeField
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Structure LeanK6.Flag.TensorSlots LeanK6.TraceBounds.Center
open scoped Kronecker
attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra send
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 170000

variable {k E H J ι : Type} [Field k] [Field E] [Fintype ι] [DecidableEq ι]
    [Ring H] [HopfAlgebra k H] [Ring J] [HopfAlgebra E J]
    {t : Table ι} {b : Basis ι k H} {c : Basis ι E J}
    (hb : Fits b t) (hc : Fits c t)
    (hs : Function.Involutive (HopfAlgebra.antipode k (A := H)))
    (hs' : Function.Involutive (HopfAlgebra.antipode E (A := J)))
    (φ : k →+* E) (h : φ ∘ read b = read c) (X Y : Letter.{0} t (read b))

local notation "s" => send φ h

theorem tensor_R (a : ι) :
    ((tensor b hb X Y).R.mat a).map φ = (tensor c hc (s X) (s Y)).R.mat a := by
  change (∑ i, ∑ j, comul (read b) a i j • (X.R.mat i ⊗ₖ Y.R.mat j)).map φ =
    ∑ i, ∑ j, comul (read c) a i j • ((X.R.mat i).map φ ⊗ₖ (Y.R.mat j).map φ)
  simp only [send_sum,send_smul,comul_ext φ h,Ultra.map_tensor]

theorem tensor_A (a : ι) :
    ((tensor b hb X Y).A.mat a).map φ = (tensor c hc (s X) (s Y)).A.mat a := by
  change (∑ i, ∑ j, (t.mulCoeff i j a : k) • (X.A.mat i ⊗ₖ Y.A.mat j)).map φ =
    ∑ i, ∑ j, (t.mulCoeff i j a : E) • ((X.A.mat i).map φ ⊗ₖ (Y.A.mat j).map φ)
  simp only [send_sum,send_smul,map_natCast,Ultra.map_tensor]

include h in
theorem unit_R (a : ι) :
    ((unit b hb).R.mat a).map φ = (unit c hc).R.mat a := by
  change (counit (read b) a • (1 : Matrix Unit Unit k)).map φ = counit (read c) a • 1
  rw [send_smul,send_one,counit_ext φ h]

include h in
theorem unit_A (a : ι) :
    ((unit b hb).A.mat a).map φ = (unit c hc).A.mat a := by
  change ((t.unitCoeff a : k) • (1 : Matrix Unit Unit k)).map φ = (t.unitCoeff a : E) • 1
  rw [send_smul,send_one,map_natCast]

theorem dual_R (a : ι) :
    ((Simple.dual b hb hs X).R.mat a).map φ = (Simple.dual c hc hs' (s X)).R.mat a := by
  change ((LeanK6.TraceBounds.Center.dual b hb X.R).mat a).map φ =
    (LeanK6.TraceBounds.Center.dual c hc (s X).R).mat a
  rw [dual_entry,dual_entry]
  simp only [Matrix.transpose_map,send_sum,send_smul,antipode_ext φ h]
  rfl

theorem dual_A (a : ι) :
    ((Simple.dual b hb hs X).A.mat a).map φ = (Simple.dual c hc hs' (s X)).A.mat a := by
  change ((∑ i, antipode (read b) i a • X.A.mat i)ᵀ).map φ =
    (∑ i, antipode (read c) i a • (X.A.mat i).map φ)ᵀ
  simp only [Matrix.transpose_map,send_sum,send_smul,antipode_ext φ h]

theorem crossing : (cross X.A Y.R).map φ = cross (s X).A (s Y).R := by
  ext i j
  simp only [cross,Matrix.map_apply,Matrix.of_apply,map_sum,map_mul]
  rfl

theorem inverse_crossing : (inverseCross X.A Y.R (antipode (read b))).map φ =
    inverseCross (s X).A (s Y).R (antipode (read c)) := by
  ext i j
  simp only [inverseCross,rev,swapped,Matrix.map_apply,Matrix.of_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,antipode_ext φ h]
  rfl

end LeanK6.ChangeField
