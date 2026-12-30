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

public import LeanK6.LinkInvariants.RibbonTangles.Letters
public import LeanK6.LinkInvariants.RibbonTangles.Charting

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Realization of the prescribed structural coupons in both orientations (§5.2) -/

noncomputable section
namespace LeanK6.Ribbon
open LeanK6.GroundField LeanK6.ColoredSpheres.Braid LeanK6.IntegralTensors.RegularMeridian
open Module Matrix
open scoped Kronecker TensorProduct

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5200

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J]
    {n : ℕ} {d : Fin n → ℕ} {ρ : J ≃ₐ[K] SplitAlg K d}
    {T : Crossing K J} {hs : Function.Involutive (HopfAlgebra.antipode K (A := J))}



open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.Flag.TensorSlots
open LeanK6.TraceBounds

variable {H ι : Type} [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {x : Slot ι → K} {b : Basis ι K H} {hb : Fits b t}

attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra State.sumWord


open BraidClosure
namespace Realization

variable [CharZero K] [∀ i, NeZero (d i)]
    (r : Realization t (read b) J) (ρ : J ≃ₐ[K] SplitAlg K d)

def frame {U : Letter.{0} t (read b)} (u : Form b hb U) :
    Charting ρ r.T r.invol (r.act U) := by
  induction u with
  | atom U => exact Classical.choice (Charting.arbitrary (r.act U))
  | box U _ _ => exact Classical.choice (Charting.arbitrary (r.act U))
  | unit => exact Charting.unit.cast (r.act_empty hb).symm
  | tensor u v hu hv => exact (hu.tensor hv).cast (r.act_tensor hb _ _).symm
  | dual s u hu => exact hu.dual.cast (r.act_contra hb _ s).symm
  | sum u hu => exact (Charting.sum hu).cast (r.act_sum _).symm

section
variable {U V : Letter.{0} t (read b)} (u : Form b hb U) (v : Form b hb V)
    (s : Function.Involutive (HopfAlgebra.antipode K (A := H)))

theorem frame_unit_front :
    (r.frame (hb := hb) ρ .unit).front = Grid.empty r.T ρ r.invol := rfl

theorem frame_unit_back :
    (r.frame (hb := hb) ρ .unit).back = Grid.empty r.T ρ r.invol := rfl

theorem frame_tensor_front :
    (r.frame ρ (u.tensor v)).front =
      (r.frame ρ u).front.tensor (r.frame ρ v).front := rfl

theorem frame_tensor_back :
    (r.frame ρ (u.tensor v)).back =
      ((r.frame ρ v).back.tensor (r.frame ρ u).back).pull (Equiv.prodComm U.V V.V) := rfl

theorem frame_dual_front :
    (r.frame ρ (u.dual s)).front = (r.frame ρ u).back := rfl

theorem frame_dual_back :
    (r.frame ρ (u.dual s)).back = (r.frame ρ u).front := rfl

theorem frame_sum_front {m : ℕ} {X : Fin m → Letter.{0} t (read b)}
    (a : ∀ i, Form b hb (X i)) :
    (r.frame ρ (.sum a)).front = Grid.direct (fun i => (r.frame ρ (a i)).front) := rfl
end

/-- Realizations track each occurrence of a word. In particular, the two
orientations are still distinguished on a self-dual letter. -/
theorem realized {s : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    {U V : Letter.{0} t (read b)} {u : Form b hb U} {v : Form b hb V}
    {f : Matrix V.V U.V K} (h : Free s u v f) :
    (r.frame ρ u).front.Map (r.frame ρ v).front f := by
  cases h with
  | ident a => exact Grid.Map.id _
  | inc a i =>
      simp only [frame_sum_front]
      exact Grid.Map.inj (fun j => (r.frame ρ (a j)).front) i
  | proj a i =>
      simp only [frame_sum_front]
      exact Grid.Map.proj (fun j => (r.frame ρ (a j)).front) i
  | assoc a b c =>
      simp only [frame_tensor_front]
      exact Grid.Map.assoc (r.frame ρ a).front (r.frame ρ b).front (r.frame ρ c).front
  | assocInv a b c =>
      simp only [frame_tensor_front]
      exact Grid.Map.assoc' (r.frame ρ a).front (r.frame ρ b).front (r.frame ρ c).front
  | lunit a =>
      simp only [frame_tensor_front, frame_unit_front]
      exact Grid.Map.left _
  | lunitInv a =>
      simp only [frame_tensor_front, frame_unit_front]
      exact Grid.Map.left' _
  | runit a =>
      simp only [frame_tensor_front, frame_unit_front]
      exact Grid.Map.right _
  | runitInv a =>
      simp only [frame_tensor_front, frame_unit_front]
      exact Grid.Map.right' _
  | dunit | dunitInv =>
      simp only [frame_dual_front, frame_unit_front, frame_unit_back]
      exact Grid.Map.id (Grid.empty r.T ρ r.invol)
  | reverse a b =>
      simp only [frame_dual_front, frame_tensor_front, frame_tensor_back]
      exact Grid.Map.pull ((r.frame ρ b).back.tensor (r.frame ρ a).back) (Equiv.prodComm _ _)
  | reverseInv a b =>
      simp only [frame_dual_front, frame_tensor_front, frame_tensor_back]
      exact Grid.Map.pull' ((r.frame ρ b).back.tensor (r.frame ρ a).back) (Equiv.prodComm _ _)
  | pivot a | pivotInv a =>
      simp only [frame_dual_front, frame_dual_back]
      exact Grid.Map.id _
  | braid a b =>
      simp only [frame_tensor_front]
      have h := ((r.frame ρ a).cross (r.frame ρ b)).over
      rw [r.crossing] at h
      exact h
  | unbraid a b =>
      simp only [frame_tensor_front]
      have h := ((r.frame ρ a).cross (r.frame ρ b)).under'
      rw [r.reverse_crossing hb _ _ s] at h
      exact h
  | cup a =>
      simp only [frame_tensor_front, frame_unit_front, frame_dual_front]
      exact (r.frame ρ a).duality.up'
  | cupLeft a =>
      simp only [frame_tensor_front, frame_unit_front, frame_dual_front]
      exact (r.frame ρ a).duality.up
  | capLeft a =>
      simp only [frame_tensor_front, frame_unit_front, frame_dual_front]
      exact (r.frame ρ a).duality.down'
  | cap a =>
      simp only [frame_tensor_front, frame_unit_front, frame_dual_front]
      exact (r.frame ρ a).duality.down

end Realization
end LeanK6.Ribbon
