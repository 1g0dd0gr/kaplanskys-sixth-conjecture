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

public import LeanK6.Divisibility.TensorProducts.Back
public import LeanK6.Divisibility.TensorProducts.IndexOps

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Reindexing words and lifting arbitrary target words. -/
noncomputable section
open Module
open scoped TensorProduct Kronecker
namespace LeanK6.Power.Half.Double.Index
open LeanK6.GroundField
variable {ι κ K H : Type} [Field K] [Ring H] [HopfAlgebra K H]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {t : Table ι} {t' : Table κ} {b : Basis ι K H}
    (hb : Fits b t) (e : ι ≃ κ) (hb' : Fits (b.reindex e) t')

set_option maxHeartbeats 490000
set_option maxRecDepth 5400

def shift {V W : Letter.{0} t (read b)} (q : V = W) (v : Form b hb V) :
    Form b hb W := q ▸ v

theorem shift_heq {V W : Letter.{0} t (read b)} (q : V = W) (v : Form b hb V) :
    HEq (shift hb q v) v := by subst W; rfl

def form {U : Letter.{0} t (read b)} (u : Form b hb U) :
    Form (b.reindex e) hb' (letter hb e hb' U) :=
  match u with
  | .atom U => .atom _
  | .box _ u v => .box _ u v
  | .unit => shift hb' (letter_unit hb e hb').symm .unit
  | .tensor u v => shift hb' (letter_tensor hb e hb' _ _).symm
      ((form u).tensor (form v))
  | .dual hs u => shift hb' (letter_dual hb e hb' hs _).symm (.dual hs (form u))
  | .sum u => shift hb' (letter_sum hb e hb' _).symm (.sum fun i => form (u i))

theorem form_unit : HEq (form hb e hb' .unit) (Form.unit (hb:=hb')) := by
  rw [form]
  exact shift_heq _ _ _

theorem form_tensor {U V : Letter.{0} t (read b)} (u : Form b hb U) (v : Form b hb V) :
    HEq (form hb e hb' (u.tensor v)) ((form hb e hb' u).tensor (form hb e hb' v)) := by
  rw [form]
  exact shift_heq _ _ _

theorem form_dual (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    {U : Letter.{0} t (read b)} (u : Form b hb U) :
    HEq (form hb e hb' (.dual hs u)) (Form.dual hs (form hb e hb' u)) := by
  rw [form]
  exact shift_heq _ _ _

theorem form_sum {n : ℕ} {U : Fin n → Letter.{0} t (read b)} (u : ∀ i, Form b hb (U i)) :
    HEq (form hb e hb' (.sum u)) (Form.sum (fun i => form hb e hb' (u i))) := by
  rw [form]
  exact shift_heq _ _ _

theorem form_surjective {U : Letter.{0} t' (read (b.reindex e))} (u : Form (b.reindex e) hb' U) :
    ∃ (V : Letter.{0} t (read b)) (v : Form b hb V),
      letter hb e hb' V = U ∧ HEq (form hb e hb' v) u := by
  induction u with
  | atom W =>
    obtain ⟨V,rfl⟩ := letter_surjective hb e hb' W
    exact ⟨V,.atom _,rfl,by rw [form]⟩
  | box W u v =>
    obtain ⟨V,rfl⟩ := letter_surjective hb e hb' W
    exact ⟨V,.box _ u v,rfl,by rw [form]⟩
  | unit => exact ⟨_,.unit,letter_unit hb e hb',form_unit hb e hb'⟩
  | tensor u v hu hv =>
    obtain ⟨U,u',rfl,hu'⟩ := hu
    obtain ⟨V,v',rfl,hv'⟩ := hv
    rw [← eq_of_heq hu',← eq_of_heq hv']
    exact ⟨_,u'.tensor v',letter_tensor hb e hb' _ _,form_tensor hb e hb' u' v'⟩
  | dual hs u hu =>
    obtain ⟨U,u',rfl,hu'⟩ := hu
    rw [← eq_of_heq hu']
    exact ⟨_,.dual hs u',letter_dual hb e hb' _ _,form_dual hb e hb' hs u'⟩
  | @sum n V vs ih =>
    choose W ws hW hws using ih
    have h : (fun i => letter hb e hb' (W i)) = V := funext hW
    subst V
    have hv : (fun i => form hb e hb' (ws i)) = vs := funext fun i => eq_of_heq (hws i)
    rw [← hv]
    exact ⟨_,.sum ws,letter_sum hb e hb' W,form_sum hb e hb' ws⟩


end LeanK6.Power.Half.Double.Index
