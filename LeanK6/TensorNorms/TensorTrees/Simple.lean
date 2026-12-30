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

public import LeanK6.TensorNorms.TensorTrees.Tags
public import LeanK6.TensorNorms.TensorTrees.Expansion

/-! # Expanding elementary comparisons in the trivalent bases -/
@[expose] public section
noncomputable section
namespace LeanK6.Tree
open LeanK6.Power.Half LeanK6.Power.Half.Double LeanK6.GroundField Matrix Module
open LeanK6.Simple LeanK6.Fusion LeanK6.Exhaust LeanK6.Rigidity LeanK6.Structure
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local implicit_reducible] W.obj Letter.tensor Letter.empty LeanK6.Flag.TensorSlots.State.contra LeanK6.Flag.TensorSlots.State.sumWord copies Copies.product Copies.singleton Copies.flip Copies.family Copies.together
set_option maxHeartbeats 200000

variable {S K H ι : Type} [Field K] [Ring H] [HopfAlgebra K H] [Fintype ι] [DecidableEq ι]
    {t : Table ι} {b : Basis ι K H} [Fintype S] [DecidableEq S]
    (hb : Fits b t) (hs : Function.Involutive (HopfAlgebra.antipode K (A := H)))
    (L : S → Letter.{0} t (read b)) (D : Shape S) (F : Rules S)

namespace Setup
variable {hb hs L D F} (P : Setup hb hs L D F)

local notation "X" => W.obj hs L hb

variable {P} {x : D.Entry F → K} (h : P.Displays x)
include h

theorem Displays.braid (a c d : S) (i : Fin (F.n (a,c,d))) :
    cross (L a).A (L c).R * P.tri.u a c d i =
      ∑ j, D.crossing F x a c d j i • P.tri.u c a d j :=
  (P.branch c a).expand_column P.family d
    (Maps.comp (P.legal (.braid (.atom (L a)) (.atom (L c)))) (P.hu a c d i))
    (fun j => D.crossing F x a c d j i) (fun j => h.over a c d j i)

theorem Displays.unbraid (a c d : S) (i : Fin (F.n (c,a,d))) :
    inverseCross (L a).A (L c).R (antipode (read b)) * P.tri.u c a d i =
      ∑ j, D.uncrossing F x a c d j i • P.tri.u a c d j :=
  (P.branch a c).expand_column P.family d
    (Maps.comp (P.legal (.unbraid (.atom (L a)) (.atom (L c)))) (P.hu c a d i))
    (fun j => D.uncrossing F x a c d j i) (fun j => h.under a c d j i)

theorem Displays.left :
    ∀ a, P.up (.left a) =
      ∑ i, D.inclusion F x (.left a) i • P.tri.u D.unit a a i :=
  fun a => (P.branch D.unit a).expand_column P.family a
    (Maps.comp (Maps.tensor b hb P.eta.hg (Maps.ident (L a)))
      (P.legal (.lunitInv (.atom (L a)))))
    (D.inclusion F x (.left a)) (h.up (.left a))

theorem Displays.right :
    ∀ a, P.up (.right a) =
      ∑ i, D.inclusion F x (.right a) i • P.tri.u a D.unit a i :=
  fun a => (P.branch a D.unit).expand_column P.family a
    (Maps.comp (Maps.tensor b hb (Maps.ident (L a)) P.eta.hg)
      (P.legal (.runitInv (.atom (L a)))))
    (D.inclusion F x (.right a)) (h.up (.right a))

theorem Displays.leftOut :
    ∀ a, P.down (.left a) =
      ∑ i, D.projection F x (.left a) i • P.tri.p D.unit a a i :=
  fun a => (P.branch D.unit a).expand_row P.family a
    (Maps.comp (P.legal (.lunit (.atom (L a))))
      (Maps.tensor b hb P.eta.hf (Maps.ident (L a))))
    (D.projection F x (.left a)) (h.down (.left a))

theorem Displays.rightOut :
    ∀ a, P.down (.right a) =
      ∑ i, D.projection F x (.right a) i • P.tri.p a D.unit a i :=
  fun a => (P.branch a D.unit).expand_row P.family a
    (Maps.comp (P.legal (.runit (.atom (L a))))
      (Maps.tensor b hb (Maps.ident (L a)) P.eta.hf))
    (D.projection F x (.right a)) (h.down (.right a))

end Setup
end LeanK6.Tree
