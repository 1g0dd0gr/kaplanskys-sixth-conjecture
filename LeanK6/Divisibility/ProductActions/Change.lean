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

public import LeanK6.Divisibility.TensorProducts.IndexCross
public import LeanK6.Divisibility.ProductActions.Echo
public import LeanK6.Divisibility.ProductActions.Low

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
set_option maxHeartbeats 390000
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
variable {U' V' W' Z' : Letter.{0} t' (read (b.reindex e))}
    {u : Form b hb U} {v : Form b hb V}
    {u' : Form (b.reindex e) hb' U'} {v' : Form (b.reindex e) hb' V'}
    {hs : Function.Involutive (HopfAlgebra.antipode (Local p) (A := H))}
local notation "φ" => form hb e hb'
local notation "pv" => (read_valid (b.reindex e) hb')
variable (M : Forgotten (b.reindex e) hb')
local notation "δ" => down hb e hb' (form hb e hb') (form_unit hb e hb') (form_tensor hb e hb') M
local notation "tagged" => exactForm hb e hb'
local notation "erase" => emptyForm hb e hb'

def old : Forgotten b hb := δ

variable {hb e hb'}
theorem Echo.price (a : Echo hb e hb' u u') (c : Echo hb e hb' v v')
    {f : Matrix V.V U.V K} {g : Matrix V'.V U'.V K} (h : HEq f g) {r : Value} :
    (old hb e hb' M).Cost u v f r ↔ M.Cost u' v' g r := by
  refine Iff.trans ?_ (cost_heq hb' M a.base c.base a.token c.token h)
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun j => h₁ (e.symm j),h₂⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨(arrows_eq hb e hb' U V).symm ▸ h₁,h₂⟩

theorem Echo.pass (a : Echo hb e hb' u u') (c : Echo hb e hb' v v')
    {f : Matrix V.V U.V K} {g : Matrix V'.V U'.V K} (h : HEq f g) (s : M.Support u' v' g) :
    (old hb e hb' M).Support u v f :=
  (a.price M c h (r := 0)).mpr s

variable (hb e hb')
end LeanK6.Power.Half.Double.Index
