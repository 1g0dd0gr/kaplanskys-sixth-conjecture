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

public import LeanK6.TensorNorms.TensorTrees.Setup
public import LeanK6.InvariantTensors.StructureConstants.Display
public import LeanK6.TensorNorms.FiniteSubsets.Words

/-! # Displaying the structure constants of a tree basis -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Fusion LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra
set_option maxHeartbeats 200000

variable {S K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} [Fintype S] [DecidableEq S]
    (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (L : S → Letter.{0} t (read b)) (D : Shape S) (F : Rules S)

namespace Setup
variable {hb hs L D F} (P : Setup hb hs L D F)

abbrev eout : Matrix Unit (L D.unit).V K := P.eta.f
abbrev ein : Matrix (L D.unit).V Unit K := P.eta.g
abbrev qout (a : S) : Matrix (L a).V (L (D.dual a)).V K := (P.q a).f
abbrev qin (a : S) : Matrix (L (D.dual a)).V (L a).V K := (P.q a).g


def up : (m : Mark S) → Matrix (Output (fun a => (L a).V) (D.label m)) (Input (fun a => (L a).V) (D.label m)) K
  | .left a => (P.ein ⊗ₖ (1 : Matrix (L a).V (L a).V K)) * perm K (Equiv.punitProd (L a).V).symm
  | .right a => ((1 : Matrix (L a).V (L a).V K) ⊗ₖ P.ein) * perm K (Equiv.prodPUnit (L a).V).symm
  | .cup a => ((1 : Matrix (L a).V (L a).V K) ⊗ₖ P.qin a) * Duality.cup K (L a).V * P.eout
  | .opposite a => (P.qin a ⊗ₖ (1 : Matrix (L a).V (L a).V K)) * Duality.cup K (L a).V * P.eout

def down : (m : Mark S) → Matrix (Input (fun a => (L a).V) (D.label m)) (Output (fun a => (L a).V) (D.label m)) K
  | .left a => perm K (Equiv.punitProd (L a).V) * (P.eout ⊗ₖ (1 : Matrix (L a).V (L a).V K))
  | .right a => perm K (Equiv.prodPUnit (L a).V) * ((1 : Matrix (L a).V (L a).V K) ⊗ₖ P.eout)
  | .cup a => P.ein * Duality.cap K (L a).V * ((1 : Matrix (L a).V (L a).V K) ⊗ₖ P.qout a)
  | .opposite a => P.ein * Duality.cap K (L a).V * (P.qout a ⊗ₖ (1 : Matrix (L a).V (L a).V K))

def tags : Tags D (fun a => (L a).V) K where
  over a c := cross (L a).A (L c).R
  under a c := inverseCross (L a).A (L c).R (antipode (read b))
  up := P.up
  down := P.down

abbrev Displays (x : D.Entry F → K) := Display P.tags P.tri x

end Setup
end LeanK6.Tree
