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

public import LeanK6.Divisibility.ProductActions.Fall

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
open LeanK6.TraceBounds.Stage

omit [DecidableEq ι] [DecidableEq κ] in
theorem backward_good {B : Type} [Fintype B] [DecidableEq B]
    (C : Action t' K B) {q : Matrix B P.V K}
    (hq : State.good (ju P).R C q) :
    State.good P.R (backward hb e hb' C) q := by
  intro i
  change q * P.R.mat i = C.mat (e i) * q
  simpa only [mat_R,e.symm_apply_apply] using hq (e i)

theorem row_good (a : Matrix Unit X.V K)
    (ha : State.good (ju X).R (Letter.empty (b.reindex e) hb' pv).R a) :
    State.good X.R (Letter.empty b hb (read_valid b hb)).R a := by
  intro i
  simpa only [mat_R,Letter.empty,ActWord.empty,counit_index e,e.symm_apply_apply] using ha (e i)

theorem passing (h : Closure (old hb e hb' M)) : Closure M := by
  intro X' P' x' u' B _ _ _ C q j L A r hq hj hA hL hcost
  obtain ⟨X,x,rfl,hx⟩ := form_surjective hb e hb' x'
  obtain ⟨P,u,rfl,hu⟩ := form_surjective hb e hb' u'
  cases eq_of_heq hx
  cases eq_of_heq hu
  have h₁ := (((tagged x).tensor (tagged u)).price M (tagged u) (f := A) (g := A) HEq.rfl (r := r)).mpr hcost
  have h₂ := h x u (backward hb e hb' C) q j L A r
    (backward_good hb e hb' C (P := P) hq) hj hA (row_good hb e hb' (X := X) _ hL) h₁
  exact ((tagged x).price M erase (f := Matrix.of fun (_ : Unit) i => ptr L i)
    (g := Matrix.of fun (_ : Unit) i => ptr L i) HEq.rfl (r := r)).mp h₂

theorem reindexed (F : ∀ N : Forgotten b hb, N.Ribbon hs → Closure N)
    (R : M.Ribbon hs) : Closure M :=
  passing hb e hb' M (F _ (fall hb e hb' M R))

theorem transfer (F : ∀ N : Forgotten b hb, N.Ribbon hs → Closure N)
    {b' : Basis κ K H} (ee : b.reindex e = b') {h' : Fits b' t'} (N : Forgotten b' h')
    (R : N.Ribbon hs) : Closure N := by
  subst b'
  exact reindexed hb e h' N F R

end LeanK6.Power.Half.Double.Index
