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

public import LeanK6.TensorNorms.Filtrations.Exterior
public import LeanK6.TensorNorms.FusionNorms.Entry

@[expose] public section

/-!
# Coordinates of the exterior tensor factors in K
-/

attribute [local implicit_reducible]
  LeanK6.Power.Half.Double.Letter.tensor
  LeanK6.Power.Half.Double.Letter.empty
  LeanK6.Flag.TensorSlots.State.contra
  LeanK6.Flag.TensorSlots.Layout.xi
  LeanK6.Flag.TensorSlots.Layout.power
  LeanK6.Flag.TensorSlots.State.sumWord


noncomputable section
set_option maxHeartbeats 360000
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
variable {p : ℕ} [Fact p.Prime] {H : Type} [Ring H] [HopfAlgebra (Local p) H]
    {m : ℕ} {d : Fin m → ℕ} [∀ j, NeZero (d j)] {b : Basis (BlockIx d) (Local p) H}
    {hb : Fits b (matrixTable d)} {Sm : Type} {Λ : Labels Sm (LeanK6.Power.Half.Double.Letter.{0} (matrixTable d) (read b))} [Dominant b hb Λ] {M : Forgotten b hb Λ}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))} (R : M.Ribbon hs)
    {U V W Z P X D J Y : Letter.{0} (matrixTable d) (read b)}
local notation "K" => Local p
local notation "𝐆" => Dominant.word b hb Λ
local notation "𝒢" => (Dominant.form : Form b hb Λ (Dominant.word b hb Λ))
local notation "pr" => Letter.tensor b hb (read_valid b hb)
local notation "Q" => State.contra b hb hs P
local notation "pw" => Layout.power b hb hs P
local notation "xi₀" => Layout.xi b hb hs P
local notation "nil₀" => Letter.empty b hb (read_valid b hb)
local notation "cc" => Cross.coord K
namespace Scene
variable {u : Form b hb Λ U} {v : Form b hb Λ V}
    {S : Stage (ν p) (U.V → Local p) (V.V → Local p)} (Z : Scene M u v S)
    [Nonempty U.V] [Nonempty V.V]

def axis : (Z.L.V → K) ≃ₗ[K] S.A.columns :=
  S.A.frame ((cc Z.L.V U.V).trans Z.src) Z.src_nat

def back : (Z.J.V → K) ≃ₗ[K] S.B.columns :=
  S.B.frame ((TensorProduct.comm K _ _).trans ((cc V.V Z.J.V).trans Z.tgt))
    (by intro f r y; simpa only [LinearEquiv.trans_apply,TensorProduct.comm_tmul] using Z.tgt_nat f y r)

omit [∀ (j : Fin m), NeZero (d j)] [Nonempty V.V] in
theorem axis_at (l : Z.L.V → K) (x : U.V → K) :
    (Z.axis l).val x = Z.src (cc _ _ (l ⊗ₜ[K] x)) := rfl

omit [∀ (j : Fin m), NeZero (d j)] [Nonempty U.V] in
theorem back_at (r : Z.J.V → K) (y : V.V → K) :
    (Z.back r).val y = Z.tgt (cc _ _ (y ⊗ₜ[K] r)) := rfl

def rails : (Z.L.V → K) ⊗[K] (Z.J.V → K) ≃ₗ[K] S.Out :=
  (TensorProduct.congr Z.axis Z.back).trans S.split.symm

theorem rails_at (l : Z.L.V → K) (r : Z.J.V → K) (x : U.V → K) (y : V.V → K) :
    S.fold (Z.rails (l ⊗ₜ[K] r) ⊗ₜ[K] (x ⊗ₜ[K] y)) =
      Z.src (cc _ _ (l ⊗ₜ[K] x)) ⊗ₜ[K] Z.tgt (cc _ _ (y ⊗ₜ[K] r)) := by
  rw [rails,LinearEquiv.trans_apply,TensorProduct.congr_tmul,S.fold_apply,Z.axis_at,Z.back_at]
end Scene
end LeanK6.Power.Half.Double.Fus.Forgotten

end
