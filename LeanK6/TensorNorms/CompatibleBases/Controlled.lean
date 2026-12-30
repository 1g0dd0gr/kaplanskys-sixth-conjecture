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

public import LeanK6.TensorNorms.CompatibleBases.Branches
public import LeanK6.TensorNorms.CompatibleBases.Duals

/-! # The basis of each fixed word is bounded up to its root factor -/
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

attribute [local implicit_reducible] LeanK6.Tree.copies Copies.flip Copies.singleton

variable {T G z} (D : T.Good N G) (hN : N ≠ 0) (hz : T.Weights G z)

include hz in
theorem Controlled.unit : T.Controlled G z .unit := by
  rintro a ⟨he⟩
  change a = T.e at he
  subst a
  exact ⟨hz.unit.forward,hz.unit.backward⟩

include D hz in
theorem Controlled.dual {u : W S} (h : T.Controlled G z u) : T.Controlled G z u.dual := by
  intro a i
  obtain ⟨hu,hp⟩ := h (T.star a) i
  have hq := Scaled.opposite (u := .atom (T.star a)) (v := .atom a) D (hz.dual a (T.q a))
  constructor
  · apply (Bound.comp D (Bound.transpose D hp) hq.forward).congr
    intro n
    have e : (z (T.star a) n)⁻¹ * ((z a * z (T.star a)) n) = z a n := by
      rw [Pi.mul_apply,mul_comm (z a n),inv_mul_cancel_left]
    rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Units.val_mul,e]
    rfl
  · apply (Bound.comp D hq.backward (Bound.transpose D hu)).congr
    intro n
    have e : ((z a * z (T.star a)) n)⁻¹ * z (T.star a) n = (z a n)⁻¹ := by
      rw [Pi.mul_apply,mul_comm (z a n),_root_.mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
    rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Units.val_mul,e]
    rfl

include D hN hz in
theorem controlled_all (w : W S) : T.Controlled G z w := by
  induction w with
  | atom a => exact Controlled.atom D a
  | unit => exact Controlled.unit hz
  | tensor _ _ h h' => exact Controlled.tensor D hN h h'
  | dual _ h => exact Controlled.dual D hz h
  | sum _ h => exact Controlled.sum D h
 
end LeanK6.Simple.Data
