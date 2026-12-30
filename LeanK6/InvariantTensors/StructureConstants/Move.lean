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

public import LeanK6.InvariantTensors.StructureConstants.Associator
public import LeanK6.InvariantTensors.FusionRules.TreeChange

/-! # Compatibility of the structural tuple with a change of trivalent bases -/
@[expose] public section
noncomputable section
namespace LeanK6.Structure.Shape
open LeanK6.Rigidity LeanK6.IntegralTensors.Orbit LeanK6.Fusion Matrix

variable {S k : Type} [Fintype S] [DecidableEq S] [Field k] (D : Shape S) (F : Rules S)
    {V : S → Type} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    (T : Trivalent F V k)

theorem fits_move (x : D.Entry F → k) (h : T.Fits (D.assoc F x))
    (g : GaugeIndex F.n → k) (hg : IsGauge F.n g) :
    (T.rebase g hg).Fits (D.assoc F (transformed F.n D.src D.tgt x g)) := by
  constructor
  · intro a b c d i
    have he : T.L a b c d = cols ((D.assoc F x).m a b c d) (T.R a b c d) :=
      funext (h.left a b c d)
    have hi : F.rightAct (Closure.flip F.n g) a b c d * F.rightAct g a b c d = 1 :=
      action_inverse _ _ _ _ _ fun i => hg i false
    change _ = cols ((D.assoc F (transformed F.n D.src D.tgt x g)).m a b c d) ((T.rebase g hg).R a b c d) i
    rw [T.rebase_L,T.rebase_R,D.assoc_move,he,cols_cols,cols_cols,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul]
  · intro a b c d i j
    rw [T.rebase_Q,T.rebase_R,D.inv_move]
    exact rows_cols _ _ _ _ _ (h.dual a b c d) _ _

end LeanK6.Structure.Shape
