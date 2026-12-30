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

public import LeanK6.Divisibility.ProductActions.RDTower

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.TraceBounds.Stage
open LeanK6.TraceBounds.External
open LeanK6.GroundField LeanK6.Power.Half LeanK6.Power.Half.Double Module
open LeanK6.Ultra LeanK6.Orthogonal
open scoped TensorProduct Kronecker
set_option maxHeartbeats 420000
set_option maxRecDepth 5500
variable {p : ℕ} [Fact p.Prime] {H ι : Type} [Fintype ι] [DecidableEq ι] {t : Table ι}
  [Ring H] [HopfAlgebra (Local p) H] {b : Basis ι (Local p) H} {hb : Fits b t}
  {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
  {HE : Type} [Ring HE] [HopfAlgebra (Local p) HE]
  (be : Basis (ι × ι) (Local p) HE) (hbe : Fits be (times t t))
  {he : read be = grid (read b) (cop (read b))}




open LeanK6.TraceBounds.External LeanK6.TraceBounds.Plank
open LeanK6.PartialTrace
local notation "K" => Local p

open LeanK6.LocalBridge
open scoped Matrix
variable {I : Type} [Fintype I] (Y : Tag b hb) (S : I → Tag b hb)
    (c : ∀ a, Matrix Y.V (S a).V (Local p)) (r : ∀ a, Matrix (S a).V Y.V (Local p))
    (hc : ∀ a, c a ∈ arrows (S a).act Y.act)
    (total : ∑ a, c a * r a = 1)

include hc total in
theorem orbit_carve (z : Y.V × Y.V) :
    orbit (read b) Y.act z = ∑ a, ∑ j,
      ((c a)ᵀ ⊗ₖ r a) j z • orbit (read b) (S a).act j := by
  have decomp (h : ι) :
      Y.act.mat h = ∑ a, c a * (S a).act.mat h * r a := by
    calc
      _ = Y.act.mat h * (∑ a, c a * r a) := by rw [total,Matrix.mul_one]
      _ = _ := by
        rw [Matrix.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [← Matrix.mul_assoc,← hc a h]
  unfold orbit coefficient
  conv_lhs =>
    enter [2,h]
    dsimp only
    rw [decomp h]
  simp only [Matrix.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.kroneckerMap_apply,Matrix.transpose_apply,Fintype.sum_prod_type,Matrix.mul_apply,
    Finset.sum_mul,Finset.smul_sum,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => ?_
  congr 1
  ac_rfl

include hc total in
theorem packet_carve {D : Type} [Fintype D] [DecidableEq D] (q : Matrix ι D K) :
    packet Y q = ∑ a, packet (S a) q * (((c a)ᵀ ⊗ₖ r a) ⊗ₖ (1 : Matrix D D K)) := by
  ext i ⟨z,w⟩
  unfold packet
  rw [op_lift, orbit_carve Y S c r hc total]
  simp only [Matrix.sum_mul, Matrix.smul_mul,Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Matrix.mul_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [op_lift, Matrix.one_apply,mul_comm]

theorem op_perm {A B J : Type} [Fintype J] [Fintype B] [DecidableEq B] [DecidableEq J]
    (F : B → Matrix J J K) (P : A ≃ B) :
    LeanK6.Flag.TensorSlots.State.op (F ∘ P) = LeanK6.Flag.TensorSlots.State.op F * (perm K P ⊗ₖ (1 : Matrix J J K)) := by
  rw [← show perm K (Equiv.refl J) = 1 by ext; simp [perm, Matrix.one_apply], Cover.paired_perm]
  ext i z
  rw [mul_perm_entry]
  rfl

theorem ptr_perm {A B J : Type} [Fintype J] [Fintype B] [DecidableEq B]
    (F : B → Matrix J J K) (P : A ≃ B) :
    (Matrix.of fun (_ : Unit) z => ptr (F ∘ P) z) =
      (Matrix.of fun (_ : Unit) z => ptr F z) * perm K P := by
  ext i z
  rw [mul_perm_entry]
  rfl


end LeanK6.TraceBounds.Stage
