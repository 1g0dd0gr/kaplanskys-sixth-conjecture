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

public import LeanK6.TensorNorms.CompatibleBases.Extend

/-! # The extension of every marked generator agrees with its concrete matrix -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Module Matrix
open LeanK6.ChangeField LeanK6.Tree LeanK6.Structure LeanK6.Rigidity LeanK6.Fusion
open LeanK6.IntegralTensors.Orbit LeanK6.Flag.TensorSlots
open scoped Kronecker
attribute [local implicit_reducible] Letter.tensor Letter.empty State.contra send
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000
set_option maxRecDepth 4500

variable {k E H J ι S : Type} [Field k] [CharZero k] [Field E] [CharZero E] [IsAlgClosed E]
    [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [Ring H] [HopfAlgebra k H] [Ring J] [HopfAlgebra E J]
    {t : Table ι} {b : Basis ι k H} {c : Basis ι E J}
    {hb : Fits b t} {hc : Fits c t}
    {hs : Function.Involutive (HopfAlgebra.antipode k (A := H))}
    {hs' : Function.Involutive (HopfAlgebra.antipode E (A := J))}
    (T : Data b hb hs S) (φ : k →+* E) (h : φ ∘ read b = read c)
    (legal : Legal c hc hs') (g : GaugeIndex T.rules.n → E) (hg : IsGauge T.rules.n g)

theorem extended_tags :
    (T.extendedSetup φ h legal g hg).tags = T.tags.extend φ := by
  have hu : (T.extendedSetup φ h legal g hg).up = fun m => (T.up m).map φ := by
    funext m
    cases m <;> simp only [Setup.up,up,Matrix.map_mul,send_perm,send_cup] <;>
      rw [Ultra.map_tensor φ,send_one] <;> rfl
  have hp : (T.extendedSetup φ h legal g hg).down = fun m => (T.down m).map φ := by
    funext m
    cases m <;> simp only [Setup.down,down,Matrix.map_mul,send_perm,send_cap] <;>
      rw [Ultra.map_tensor φ,send_one] <;> rfl
  have ho : (fun a c₀ => cross (T.changedLabels φ h a).A (T.changedLabels φ h c₀).R) =
      fun a c₀ => (cross (T.L a).A (T.L c₀).R).map φ :=
    funext fun a => funext fun c₀ => (ChangeField.crossing φ h (T.L a) (T.L c₀)).symm
  have hi : (fun a c₀ => inverseCross (T.changedLabels φ h a).A (T.changedLabels φ h c₀).R
      (antipode (read c))) =
      fun a c₀ => (inverseCross (T.L a).A (T.L c₀).R (antipode (read b))).map φ :=
    funext fun a => funext fun c₀ => (ChangeField.inverse_crossing φ h (T.L a) (T.L c₀)).symm
  rw [Setup.tags,hu,hp,ho,hi]
  rfl

end LeanK6.Simple.Data
