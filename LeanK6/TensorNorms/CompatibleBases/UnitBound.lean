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

public import LeanK6.TensorNorms.CompatibleBases.AtStage

/-! # Both changes of coordinates by the trace-dual matrix units -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField
open LeanK6.Ribbon LeanK6.Exhaust LeanK6.Tower Module Matrix Filter
open LeanK6.IntegralTensors.Orbit
open LeanK6.Tree LeanK6.Structure LeanK6.Rigidity
open scoped Kronecker
open LeanK6.Flag.TensorSlots

attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

variable {p : ℕ} [Fact p.Prime] {H ι S : Type} [Ring H] [HopfAlgebra (PadicAlgCl p) H]
    [Fintype ι] [DecidableEq ι] {t : Table ι} {b : Basis ι (PadicAlgCl p) H}
    {hb : Fits b t} {hs : Function.Involutive (HopfAlgebra.antipode (PadicAlgCl p) (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) {N : ℕ} (G : ℕ → T.Stage)

local notation "k" => PadicAlgCl p

variable (z : S → ℕ → (PadicAlgCl p)ˣ)

variable {T G z} (D : T.Good N G) (C : ∀ w, T.Controlled G z w)

include D C

theorem matrix_unit_bound (u v : W S) (a : S) (i : (T.slots v).I a) (j : (T.slots u).I a) :
    T.Bound G u v (fun n =>
      ((T.tree G z n u).matrixUnit (T.tree G z n v) ⟨a,i,j⟩).val) := by
  apply (Bound.comp D (C v a i).1 (C u a j).2).congr
  intro n
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Units.mul_inv,one_smul]
  rfl

theorem tree_vectors (u v : W S) (j : (T.slots u).Index (T.slots v)) :
    BVec (T.baseSeq G u v) (fun n => (T.setup G z n).basis u v j) := by
  obtain ⟨a,i,j⟩ := j
  simp only [Setup.basis,Frame.basis_apply]
  exact (matrix_unit_bound D C u v a i j).coords

theorem trace_dual_vectors (u v : W S) (l : T.Idx u v) :
    BVec (fun n => (T.setup G z n).basis u v) (fun n => T.basis (G n) u v l) := by
  rintro ⟨a,i,j⟩
  have h := Bound.trace D (matrix_unit_bound D C v u a j i) (Bound.basic G u v l)
  refine ((Bdd.const ((T.d a : k)⁻¹)).mul h).congr (Eventually.of_forall fun n => ?_)
  rw [(T.tree G z n u).trace_unit (T.tree G z n v) T.family]
  change (T.d a : k)⁻¹ * (_ * (T.d a : k)) = _
  rw [mul_comm _ (T.d a : k),inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (T.pos a).ne')]

 
end LeanK6.Simple.Data
