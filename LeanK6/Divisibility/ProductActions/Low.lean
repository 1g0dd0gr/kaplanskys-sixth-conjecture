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

public import LeanK6.Divisibility.ProductActions.Shift
public import LeanK6.Divisibility.TensorProducts.IndexOps

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open Module Matrix
open scoped TensorProduct Kronecker Matrix
namespace LeanK6.Power.Half.Double.Index
open LeanK6.GroundField LeanK6.Orthogonal LeanK6.PartialTrace
open LeanK6.Ultra (Local ν)
open LeanK6.Flag.TensorSlots
set_option maxHeartbeats 145000
set_option synthInstance.maxHeartbeats 68000
set_option maxRecDepth 6000
variable {p : ℕ} [Fact p.Prime] {ι κ H : Type} [Ring H] [HopfAlgebra (Local p) H]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {t : Table ι} {t' : Table κ} {b : Basis ι (Local p) H}
    (hb : Fits b t) (e : ι ≃ κ) (hb' : Fits (b.reindex e) t')
    {U V W Z X P : Letter.{0} t (read b)}
local notation "K" => Local p
local notation "ju" => letter hb e hb'
local notation "M₁" => Forgotten (b.reindex e) hb'
variable (φ : ∀ {U : Letter.{0} t (read b)}, Form b hb U → Form (b.reindex e) hb' (letter hb e hb' U))
    (φ₀ : HEq (φ .unit) (Form.unit : Form (b.reindex e) hb' _))
    (φ₂ : ∀ {U V : Letter.{0} t (read b)} (u : Form b hb U) (v : Form b hb V),
      HEq (φ (u.tensor v)) ((φ u).tensor (φ v)))
    (M : Forgotten (b.reindex e) hb')
local notation "sh" => arrowShift hb e hb'

def low (u : Form b hb U) (v : Form b hb V) (f : arrows U.R V.R) : Value :=
  M.gauge (φ u) (φ v) (sh U V f)

theorem low_rate (u : Form b hb U) (v : Form b hb V) (f : arrows U.R V.R) :
    low hb e hb' φ M u v f = M.rate (φ u) (φ v) f.val :=
  (M.rate_of (φ u) (φ v) f.val (sh U V f).property).symm

include φ₂ in
theorem low_tensor (u : Form b hb U) (v : Form b hb V) (w : Form b hb W) (z : Form b hb Z)
    (f : arrows U.R V.R) (g : arrows W.R Z.R) :
    low hb e hb' φ M (u.tensor w) (v.tensor z)
      ⟨f.val ⊗ₖ g.val,arrows.tensor (read_valid b hb) f.property g.property⟩ =
    low hb e hb' φ M u v f + low hb e hb' φ M w z g := by
  rw [low_rate]
  let a := sh U V f
  let d := sh W Z g
  have c := M.tensor (φ u) (φ v) (φ w) (φ z) a d
  have q := M.rate_of ((φ u).tensor (φ w)) ((φ v).tensor (φ z)) _
    (arrows.tensor (read_valid (b.reindex e) hb') a.property d.property)
  exact (rate_heq hb' M (letter_tensor hb e hb' U W) (letter_tensor hb e hb' V Z)
    (φ₂ u w) (φ₂ v z) HEq.rfl).trans (q.trans c)

include φ₀ in
theorem low_unit :
    low hb e hb' φ M .unit .unit ⟨1,arrows.ident _⟩ = 0 := by
  rw [low_rate]
  have h := letter_unit hb e hb'
  exact (rate_heq hb' M h h φ₀ φ₀ HEq.rfl).trans ((M.rate_of .unit .unit _ (arrows.ident _)).trans M.unit)

include φ₂ φ₀ in
def down : Forgotten b hb where
  gauge := low hb e hb' φ M
  C := M.C
  nonneg := M.nonneg
  norm {U V} u v := (M.norm (φ u) (φ v)).pullback (sh U V).toLinearMap (sh U V).injective
  gap {U V} u v := gap_shift (arrows_eq hb e hb' U V) (arrows_eq hb e hb' V U)
    (M.gap (φ u) (φ v))
  comp {U V W} u v w g f := M.comp (φ u) (φ v) (φ w) (sh V W g) (sh U V f)
  tensor := low_tensor hb e hb' φ φ₂ M
  unit := low_unit hb e hb' φ φ₀ M

end LeanK6.Power.Half.Double.Index
