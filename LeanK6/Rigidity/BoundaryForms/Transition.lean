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

public import LeanK6.Rigidity.BoundaryForms.Change

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory
open LeanK6.PeriodMaps LeanK6.PeriodMaps.Harmonic LeanK6.PeriodMaps.Spheres
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.Divisibility.Orbifold

namespace LeanK6.Divisibility.RootForms
open Cochain Moduli Elliptic Topology Filter
open scoped RealInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.complexToReal
open ClosedHermitianForm (coords)
open BoundaryRigidity

variable {m r : ℕ} [NeZero r] (hm : 2 ≤ m)
    (E : LocalSystem (rootAtlas m r).Orb) (ss : E.Semisimple) (a : E.H)
local notation "Ω" => stack r hm

include ss

theorem lifted_move (p q : Labelled m r) (g : Twisted m r) (x y : Labelled m r) :
    lifted hm E a p (g • x) (g • y) =
      E.T ((rootModel hm).map (modelEdge p q g)) (lifted hm E a q x y) := by
  let L := E.pull (rootModel hm)
  have tt := root_model_semisimple hm E ss
  have h := Point.form_deck theory (stack r hm) _ (Point.split _ tt (modelPoint p))
    (Point.restrict L (modelPoint p) (E.pullH (rootModel hm) a)) g x y
  have e := Point.change_form theory (stack r hm) L tt (E.pullH (rootModel hm) a)
    (modelPoint p) (modelPoint q) x y
  refine h.trans ((congrArg (L.T (modelEdge p p g)) e).trans ?_)
  rw [← L.comp]
  exact congrArg (fun b => L.T b (lifted hm E a q x y)) (congrArg (modelEdge p q) (mul_one g))

theorem transition (g : Twisted m r) (p q : Labelled m r) (he : g • q = p) (v : (Ω).K.E) :
    atLift hm E a p (deckDirection hm g q v) =
      E.T ((rootModel hm).map (modelEdge p q g)) (atLift hm E a q v) := by
  subst p
  let w := fun x y => lifted hm E a (g • q) (g • x) (g • y)
  have h := (regular hm E ss a (g • q)).pull (s := Ω) (f := fun x => g • x)
    (deck_hol hm g) (w' := w) (fun _ _ => rfl) q v
  exact h.symm.trans ((regular hm E ss a q).map (E.T ((rootModel hm).map (modelEdge (g • q) q g)))
    (lifted_move hm E ss a (g • q) q g) q v)

theorem jump_tangent (p q : Labelled m r) (g : Gauge m r) (e : rotate g q.proj = p.proj)
    (v : (Ω).K.E) :
    atLift hm E a p (deckDirection hm (root_paths hm p q (rootJump g e)) q v) =
      E.T (rootJump g e) (atLift hm E a q v) := by
  rw [transition hm E ss a _ p q (root_jump_lift hm p q g e).2,root_model_inv]
  rfl

theorem chart_tangent (p q : Labelled m r) (g : Twisted m r) (e : g • q = p)
    {φ : (Ω).K.E → (Ω).K.E} (hc : ContinuousAt φ 0) (h0 : φ 0 = 0)
    (he : ∀ᶠ z in 𝓝 0, g • (Ω).K.c q z = (Ω).K.c p (φ z)) (v : (Ω).K.E) :
    atLift hm E a p (fderiv ℝ φ 0 v) =
      E.T (rootJump (turns m r g) ((rotate_turns g q).trans (congrArg Bundle.TotalSpace.proj e)))
        (atLift hm E a q v) := by
  have e' := transition hm E ss a g p q e v
  rw [root_model_jump hm g e,deck_eq hm g q hc h0 (by rw [e]; exact he)] at e'
  exact e'

theorem overlap (p q : Labelled m r) (e : q.proj = p.proj) (v : (Ω).K.E) :
    let b : rootPoint p.proj ⟶ rootPoint q.proj := eqToHom (congrArg rootPoint e.symm)
    atLift hm E a p (deckDirection hm (root_paths hm p q b) q v) =
      E.T b (atLift hm E a q v) := by
  intro b
  have h : rootJump 1 ((rotate_one q.proj).trans e) = b := root_jump_eq e.symm
  exact h ▸ jump_tangent hm E ss a p q _ ((rotate_one q.proj).trans e) v


end LeanK6.Divisibility.RootForms
end
