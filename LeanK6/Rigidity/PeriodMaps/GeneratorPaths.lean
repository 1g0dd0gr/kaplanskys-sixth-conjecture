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

public import LeanK6.Rigidity.PeriodMaps.ReadCluster
public import LeanK6.Rigidity.PeriodMaps.FrameTrack
public import LeanK6.Rigidity.PeriodMaps.ClusterPair
public import LeanK6.Rigidity.PeriodMaps.TrivialMotion

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 7000

/-! # From smoothing paths to the four-point monodromies
The geometric input is expressed in the original group. The two peripheral
operators, all four frame operators and their contragredient action are
then determined on the uncut presentation. -/
noncomputable section
namespace LeanK6.PeriodMaps.Family
open Module InvariantIntegral FourFaces Canonical Unpack
open LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators

variable {k : Type} [Field k] [CharZero k] {J : Type*} [Ring J] [HopfAlgebra k J]
  {ι : Type} [DecidableEq ι] [Fintype ι] {C : ι → Label k J} {T : Crossing k J}
  {p : List ι} {r : ℕ} {G : Type*} [Group G]
  {u : Period k G (Dual k (invSpace (Label.act (wordOf C p))))} {X : Type}
  {law : BraidRelations C T p u}
  (d : TrackRows law 3 (Four.Framed r) X)

local notation "γ" => peripheral r (MonoidHom.id (Four.Framed r))
local notation "A" => fun a => Label.act (wordOf C a)
local notation "W" => fun i => invSpace (Action.src (multiAction C T 3) i)

/-- The images of the standard loops after smoothing at the chosen arrival path. Each word
refers to the positions of the leaves. -/
structure GeneratorPaths : Prop where
  frame : ∀ a b c l : List ι, ∀ hi : hits C T 3 (tally p) (a,b,c,l), ∀ j : Fin 4,
    d.routed (a,b,c,l) hi (Four.rotation r j) (spinWord C T 3 (a,b,c,l) j.val p.length)
  turn : ∀ a b c l : List ι, ∀ hi : hits C T 3 (tally p) (a,b,c,l), ∀ s : Bool,
    d.routed (a,b,c,l) hi (γ s) (centralPair a b c s p.length)

variable {d}

def GeneratorPaths.motion (paths : GeneratorPaths d)
    (hs : Function.Involutive (HopfAlgebra.antipode k («A» := J)))
    (hC : ∀ i, (C i).act T.curl = 1)
    (a b c l : List ι) (hi : hits C T 3 (tally p) (a,b,c,l)) :
    MotionAt C T a b c l r (d.b (a,b,c,l)).period := by
  let i := (a,b,c,l)
  let e := (d.anchor i hi).fiber
  letI : Module.Finite k (W i) := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  refine {
    σ := primal (d.b i).T
    dual := dual_primal (d.b i).T
    twist := ?_
    turns := ?_ }
  · intro j v
    exact d.routed_read i hi _ _ (paths.frame a b c l hi j)
      (frameSlot C T 3 i j.val)
      (spin_tracks C T hs hC 3 i j.val p.length (d.anchor i hi).size) v
  intro s v
  exact d.routed_read i hi _ _ (paths.turn a b c l hi s)
    (sourceTurn T (A a) (A b) (A c) s)
    (centralPair_tracks C T hs hC a b c l s p.length (d.anchor i hi).size) v

end LeanK6.PeriodMaps.Family
end
