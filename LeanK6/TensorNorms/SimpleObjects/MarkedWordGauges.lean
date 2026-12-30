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
public import LeanK6.TensorNorms.TensorTrees.Assoc
public import LeanK6.TensorNorms.TensorTrees.Cross
public import LeanK6.TensorNorms.SimpleObjects.Package
/-!
The marked presentation in each trivalent gauge with the induced matrix units on
bracketed words.
-/
@[expose] public section
noncomputable section
namespace LeanK6.Simple.Data
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Fusion LeanK6.Rigidity LeanK6.Structure LeanK6.IntegralTensors.Orbit LeanK6.Tree
open scoped Kronecker
attribute [local implicit_reducible] Letter.tensor Letter.empty
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000
variable {K H ι S : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} {hb : Fits b t}
    {hs : Function.Involutive (HopfAlgebra.antipode K (A := H))}
    [Fintype S] [DecidableEq S] (T : Data b hb hs S) [CharZero K]
    (g : GaugeIndex T.rules.n → K) (hg : IsGauge T.rules.n g)

def markedWordGauge : Setup hb hs T.L T.shape T.rules where
  legal := T.legal
  family := T.family
  inv := T.star_star
  eta := T.eta
  q := T.q
  tri := T.trivalent.rebase g hg
  hu a c d i := by
    dsimp only [Trivalent.rebase, cols]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ ((T.decomp a c).hu d j)
  hp a c d i := by
    dsimp only [Trivalent.rebase, rows]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ ((T.decomp a c).hp d j)
  z _ := 1

theorem markedWordGauge_tags : (T.markedWordGauge g hg).tags = T.tags := by
  have hu : (T.markedWordGauge g hg).up = T.up := by funext m; cases m <;> rfl
  have he : (T.markedWordGauge g hg).down = T.down := by funext m; cases m <;> rfl
  rw [Setup.tags,hu,he]
  rfl

theorem markedWordGauge_displays : (T.markedWordGauge g hg).Displays
    (transformed T.rules.n T.shape.src T.shape.tgt T.tuple g) := by
  unfold Setup.Displays
  rw [T.markedWordGauge_tags]
  exact T.displays.move g hg
end LeanK6.Simple.Data
