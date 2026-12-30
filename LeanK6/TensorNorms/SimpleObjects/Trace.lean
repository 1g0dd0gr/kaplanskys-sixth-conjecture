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

public import LeanK6.TensorNorms.SimpleObjects.Units
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The trace pairing and the dual matrix units of §5.4 -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module

variable {S K ι : Type} [Field K] [Fintype ι] {t : Table ι} {x : Slot ι → K}
    [Fintype S] [DecidableEq S] {L : S → Letter.{0} t x}
    {X Y : Letter.{0} t x}

def pairing (X Y : Letter.{0} t x) : Maps Y X →ₗ[K] Dual K (Maps X Y) where
  toFun f :=
    { toFun := fun g => Matrix.trace (f.val * g.val)
      map_add' := by intro g h; simp [Matrix.mul_add]
      map_smul' := by intro c g; simp [Matrix.mul_smul] }
  map_add' := by intros; ext g; simp [Matrix.add_mul]
  map_smul' := by intros; ext g; simp [Matrix.smul_mul]

namespace Decomp
variable (P : Decomp L X) (Q : Decomp L Y) (H : Family L)

def opposite (i : P.Index Q) : Q.Index P := ⟨i.1,i.2.2,i.2.1⟩

theorem trace_matrixUnit (i : P.Index Q) (f : Maps X Y) :
    trace ((Q.matrixUnit P (P.opposite Q i)).val * f.val) =
      P.coefficients Q H f i * (Fintype.card (L i.1).V : K) := by
  obtain ⟨a,j,l⟩ := i
  change trace (P.u a l * Q.p a j * f.val) = _
  rw [Matrix.mul_assoc,trace_mul_comm]
  change trace (P.entry Q f a j l) = _
  rw [P.scalar Q H,trace_smul,trace_one]
  rfl

variable [CharZero K]

include H in
theorem card_ne_zero (a : S) : (Fintype.card (L a).V : K) ≠ 0 := by
  have := H.pos a
  exact Nat.cast_ne_zero.mpr (Fintype.card_pos.ne')

include P Q H in
theorem pairing_injective : Function.Injective (pairing X Y) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  apply (Q.equiv P H).injective
  rw [map_zero]
  funext i
  have he := LinearMap.congr_fun hf (P.matrixUnit Q (Q.opposite P i))
  change trace (f.val * (P.matrixUnit Q (Q.opposite P i)).val) = 0 at he
  rw [trace_mul_comm,Q.trace_matrixUnit P H] at he
  exact (mul_eq_zero.mp he).resolve_right (card_ne_zero H _)

include P Q H in
theorem dim_dual : finrank K (Maps Y X) = finrank K (Dual K (Maps X Y)) := by
  apply Nat.le_antisymm (LinearMap.finrank_le_finrank_of_injective (P.pairing_injective Q H))
  have h := LinearMap.finrank_le_finrank_of_injective (Q.pairing_injective P H)
  rw [Subspace.dual_finrank_eq] at *
  exact h

def perfect : Maps Y X ≃ₗ[K] Dual K (Maps X Y) :=
  LinearEquiv.ofBijective (pairing X Y)
    ⟨P.pairing_injective Q H,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (P.dim_dual Q H)).mp (P.pairing_injective Q H)⟩

theorem perfect_apply (g : Maps Y X) (f : Maps X Y) :
    P.perfect Q H g f = trace (g.val * f.val) := rfl

theorem dual_matrixUnit (i : P.Index Q) :
    (P.perfect Q H).symm ((P.basis Q H).coord i) =
      (Fintype.card (L i.1).V : K)⁻¹ • Q.matrixUnit P (P.opposite Q i) := by
  apply (P.perfect Q H).injective
  rw [LinearEquiv.apply_symm_apply,map_smul]
  ext f
  change (P.basis Q H).repr f i = _ * P.perfect Q H _ f
  rw [P.basis_repr,P.perfect_apply,P.trace_matrixUnit Q H,mul_comm _ (Fintype.card _ : K),
    ← mul_assoc,inv_mul_cancel₀ (card_ne_zero H i.1),one_mul]

end Decomp
end LeanK6.Simple
