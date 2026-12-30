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

public import LeanK6.Divisibility.ProductActions.Change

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

theorem fall (R : M.Ribbon hs) : (old hb e hb' M).Ribbon hs where
  ident u := (tagged u).pass M (tagged u) HEq.rfl (R.ident (φ u))
  inc u i := (tagged (u i)).pass M (sumForm hb e hb' u) HEq.rfl
    (R.inc (fun j => φ (u j)) i)
  proj u i := (sumForm hb e hb' u).pass M (tagged (u i)) HEq.rfl
    (R.proj (fun j => φ (u j)) i)
  assoc u v w := by
    let a := ((tagged u).tensor (tagged v)).tensor (tagged w)
    let c := (tagged u).tensor ((tagged v).tensor (tagged w))
    exact ⟨a.pass M c HEq.rfl (R.assoc (φ u) (φ v) (φ w)).1,
      c.pass M a HEq.rfl (R.assoc (φ u) (φ v) (φ w)).2⟩
  lunit u := by
    let a := (erase).tensor (tagged u)
    exact ⟨a.pass M (tagged u) HEq.rfl (R.lunit (φ u)).1,
      (tagged u).pass M a HEq.rfl (R.lunit (φ u)).2⟩
  runit u := by
    let a := (tagged u).tensor erase
    exact ⟨a.pass M (tagged u) HEq.rfl (R.runit (φ u)).1,
      (tagged u).pass M a HEq.rfl (R.runit (φ u)).2⟩
  dunit := ⟨((erase).dual hs).pass M erase HEq.rfl R.dunit.1,
    (erase).pass M ((erase).dual hs) HEq.rfl R.dunit.2⟩
  reverse u v := by
    let a := ((tagged u).tensor (tagged v)).dual hs
    let c := ((tagged v).dual hs).tensor ((tagged u).dual hs)
    exact ⟨a.pass M c HEq.rfl (R.reverse (φ u) (φ v)).1,
      c.pass M a HEq.rfl (R.reverse (φ u) (φ v)).2⟩
  pivot u := by
    let a := ((tagged u).dual hs).dual hs
    exact ⟨(tagged u).pass M a HEq.rfl (R.pivot (φ u)).1,a.pass M (tagged u) HEq.rfl (R.pivot (φ u)).2⟩
  braid {U V} u v := ((tagged u).tensor (tagged v)).pass M ((tagged v).tensor (tagged u))
    (heq_of_eq (cross_index hb e hb' U.A V.R).symm) (R.braid (φ u) (φ v))
  unbraid {U V} u v := ((tagged v).tensor (tagged u)).pass M ((tagged u).tensor (tagged v))
    (heq_of_eq (inverse_cross_antipode_index hb e hb' U.A V.R).symm) (R.unbraid (φ u) (φ v))
  cup u := (erase).pass M (((tagged u).dual hs).tensor (tagged u)) HEq.rfl (R.cup (φ u))
  cupLeft u := (erase).pass M ((tagged u).tensor ((tagged u).dual hs)) HEq.rfl (R.cupLeft (φ u))
  capLeft u := (((tagged u).dual hs).tensor (tagged u)).pass M erase HEq.rfl (R.capLeft (φ u))
  cap u := ((tagged u).tensor ((tagged u).dual hs)).pass M erase HEq.rfl (R.cap (φ u))

end LeanK6.Power.Half.Double.Index
