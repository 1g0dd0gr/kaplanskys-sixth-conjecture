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

public import LeanK6.TensorNorms.Filtrations.Successor
public import LeanK6.TensorNorms.FusionNorms.Presentation

@[expose] public section

/-!
# Exterior coordinates after a further tensor cut in K
-/

attribute [local implicit_reducible]
  LeanK6.Flag.TensorSlots.State.sumWord


noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000
namespace LeanK6.Power.Half.Double.Fus.Forgotten
open LeanK6.GroundField LeanK6.Orthogonal Module Matrix
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots hiding Letter Slot
open LeanK6.PartialTrace
open scoped Kronecker TensorProduct
open LeanK6.Flag
attribute [local instance] tpFinite
variable {F A B C D T : Type} [Field F] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [AddCommGroup T] [Module F T]
local notation "cf" => Cross.coord F
local notation "tw" => relabel F

theorem shuffle_left (a : A → F) (b : B → F) (c : C → F) :
    tw (Equiv.prodAssoc A B C) (cf (A × B) C (cf A B (a ⊗ₜ[F] b) ⊗ₜ[F] c)) =
      cf A (B × C) (a ⊗ₜ[F] cf B C (b ⊗ₜ[F] c)) := by
  funext ⟨i,j,k⟩
  change cf (A × B) C (cf A B (a ⊗ₜ[F] b) ⊗ₜ[F] c) ((i,j),k) = _
  simp only [Cross.coord_tmul,mul_assoc]

theorem shuffle_right (a : A → F) (b : B → F) (c : C → F) :
    tw (Equiv.prodAssoc A B C).symm (cf A (B × C) (a ⊗ₜ[F] cf B C (b ⊗ₜ[F] c))) =
      cf (A × B) C (cf A B (a ⊗ₜ[F] b) ⊗ₜ[F] c) := by
  exact (tw (Equiv.prodAssoc A B C)).symm_apply_eq.mpr (shuffle_left a b c).symm

theorem left_slot_act (b : B → F) (c : C → F) (f : Module.End F (C → F)) :
    (Site.leftSlot F B C).op f (cf B C (b ⊗ₜ[F] c)) = cf B C (b ⊗ₜ[F] f c) := by
  apply (cf B C).symm.injective
  rw [Site.leftSlot,LeanK6.Flag.TensorSlots.Slot.rotate_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  exact LinearMap.lTensor_tmul (B → F) f b c

theorem right_slot_act (a : A → F) (b : B → F) (f : Module.End F (A → F)) :
    (Site.rightSlot F A B).op f (cf A B (a ⊗ₜ[F] b)) = cf A B (f a ⊗ₜ[F] b) := by
  apply (cf A B).symm.injective
  rw [Site.rightSlot,LeanK6.Flag.TensorSlots.Slot.rotate_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  exact LinearMap.rTensor_tmul (B → F) f b a

theorem next_axis {S : LeanK6.Flag.TensorSlots.Slot F (B × C → F) T}
    {e : (A × B × C → F) ≃ₗ[F] T}
    (he : ∀ m l x, S.op m (e (cf A (B × C) (l ⊗ₜ[F] x))) = e (cf A (B × C) (l ⊗ₜ[F] m x)))
    (f : Module.End F (C → F)) (a : A × B → F) (c : C → F) :
    (S.through (Site.leftSlot F B C)).op f
      (e (tw (Equiv.prodAssoc A B C) (cf _ _ (a ⊗ₜ[F] c)))) =
      e (tw (Equiv.prodAssoc A B C) (cf _ _ (a ⊗ₜ[F] f c))) := by
  obtain ⟨z,rfl⟩ := (cf A B).surjective a
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add,TensorProduct.add_tmul,h,k]
  | tmul l b =>
    rw [shuffle_left,shuffle_left]
    exact (he _ _ _).trans (by rw [left_slot_act])

theorem next_back {S : LeanK6.Flag.TensorSlots.Slot F (A × B → F) T}
    {e : ((A × B) × C → F) ≃ₗ[F] T}
    (he : ∀ m x r, S.op m (e (cf (A × B) C (x ⊗ₜ[F] r))) = e (cf (A × B) C (m x ⊗ₜ[F] r)))
    (f : Module.End F (A → F)) (a : A → F) (c : B × C → F) :
    (S.through (Site.rightSlot F A B)).op f
      (e (tw (Equiv.prodAssoc A B C).symm (cf _ _ (a ⊗ₜ[F] c)))) =
      e (tw (Equiv.prodAssoc A B C).symm (cf _ _ (f a ⊗ₜ[F] c))) := by
  obtain ⟨z,rfl⟩ := (cf B C).surjective c
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add,TensorProduct.tmul_add,h,k]
  | tmul b r =>
    rw [shuffle_right,shuffle_right]
    exact (he _ _ _).trans (by rw [right_slot_act])
end LeanK6.Power.Half.Double.Fus.Forgotten

end
