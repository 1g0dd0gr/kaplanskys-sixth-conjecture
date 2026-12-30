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

public import LeanK6.TensorNorms.SimpleObjects.Bends
public import LeanK6.LinkInvariants.RibbonTangles.Finite

/-! # Partial traces and the structural morphisms on central letters -/
@[expose] public section
noncomputable section
namespace LeanK6.Simple
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Flag.TensorSlots LeanK6.Fusion
open scoped Kronecker

variable {K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
  {t : Table ι} (b : Basis ι K H) (hb : Fits b t)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))

abbrev Obj := Letter.{0} t (read b)
abbrev tensor := Letter.tensor.{0} b hb (read_valid b hb)
abbrev unit := Letter.empty.{0} b hb (read_valid b hb)
abbrev dual := State.contra b hb hs

def Legal : Prop :=
  ∀ {X Y : Obj (t := t) b} {u : Form b hb X} {v : Form b hb Y} {f : Matrix Y.V X.V K},
    Ribbon.Free hs u v f → f ∈ Maps X Y

namespace Legal
variable {b hb hs} (h : Legal b hb hs) (U V W : Obj (t := t) b)

include h

theorem opening_left :
    openLeft K U.V W.V ∈ Maps U (tensor b hb (dual b hb hs W) (tensor b hb W U)) :=
  Maps.comp (Maps.comp (h (.assoc (.dual hs (.atom W)) (.atom W) (.atom U)))
    (Maps.tensor b hb (h (.cup (.atom W))) (Maps.ident U))) (h (.lunitInv (.atom U)))

theorem closing_left :
    closeLeft K U.V W.V ∈ Maps (tensor b hb (dual b hb hs W) (tensor b hb W U)) U :=
  Maps.comp (Maps.comp (h (.lunit (.atom U)))
    (Maps.tensor b hb (h (.capLeft (.atom W))) (Maps.ident U)))
    (h (.assocInv (.dual hs (.atom W)) (.atom W) (.atom U)))

theorem opening_right :
    openRight K U.V W.V ∈ Maps U (tensor b hb (tensor b hb U W) (dual b hb hs W)) :=
  Maps.comp (Maps.comp (h (.assocInv (.atom U) (.atom W) (.dual hs (.atom W))))
    (Maps.tensor b hb (Maps.ident U) (h (.cupLeft (.atom W))))) (h (.runitInv (.atom U)))

theorem closing_right :
    closeRight K U.V W.V ∈ Maps (tensor b hb (tensor b hb U W) (dual b hb hs W)) U :=
  Maps.comp (Maps.comp (h (.runit (.atom U)))
    (Maps.tensor b hb (Maps.ident U) (h (.cap (.atom W)))))
    (h (.assoc (.atom U) (.atom W) (.dual hs (.atom W))))

theorem first_mem (f : Matrix (W.V × V.V) (W.V × U.V) K)
    (hf : f ∈ Maps (tensor b hb W U) (tensor b hb W V)) :
    first f ∈ Maps U V := by
  rw [← left_trace]
  exact Maps.comp (Maps.comp (h.closing_left V W)
    (Maps.tensor b hb (Maps.ident (dual b hb hs W)) hf)) (h.opening_left U W)

theorem second_mem (f : Matrix (V.V × W.V) (U.V × W.V) K)
    (hf : f ∈ Maps (tensor b hb U W) (tensor b hb V W)) :
    second f ∈ Maps U V := by
  rw [← right_trace]
  exact Maps.comp (Maps.comp (h.closing_right V W)
    (Maps.tensor b hb hf (Maps.ident (dual b hb hs W)))) (h.opening_right U W)

end Legal
end LeanK6.Simple
