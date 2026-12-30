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

public import LeanK6.Divisibility.TensorProducts.Form
public import LeanK6.TensorNorms.Filtrations.Closure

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

structure Echo (u : Form b hb U) (u' : Form (b.reindex e) hb' U') : Prop where
  base : ju U = U'
  token : HEq (φ u) u'

theorem exactForm (u : Form b hb U) : Echo hb e hb' u (φ u) := ⟨rfl,HEq.rfl⟩

theorem emptyForm : Echo hb e hb' .unit .unit :=
  ⟨letter_unit hb e hb',form_unit hb e hb'⟩

theorem sumForm {n : ℕ} {U : Fin n → Letter.{0} t (read b)} (u : ∀ i, Form b hb (U i)) :
    Echo hb e hb' (.sum u) (.sum (fun i => φ (u i))) :=
  ⟨letter_sum hb e hb' U,form_sum hb e hb' u⟩

variable {hb e hb'}
namespace Echo

theorem tensor (f : Echo hb e hb' u u') (g : Echo hb e hb' v v') :
    Echo hb e hb' (u.tensor v) (u'.tensor v') := by
  obtain ⟨rfl,h⟩ := f
  obtain ⟨rfl,k⟩ := g
  rw [← eq_of_heq h,← eq_of_heq k]
  exact ⟨letter_tensor hb e hb' U V,form_tensor hb e hb' u v⟩

theorem dual (f : Echo hb e hb' u u') (hs : Function.Involutive (HopfAlgebra.antipode K (A := H))) :
    Echo hb e hb' (u.dual hs) (u'.dual hs) := by
  obtain ⟨rfl,h⟩ := f
  rw [← eq_of_heq h]
  exact ⟨letter_dual hb e hb' hs U,form_dual hb e hb' hs u⟩
end Echo

end LeanK6.Power.Half.Double.Index
