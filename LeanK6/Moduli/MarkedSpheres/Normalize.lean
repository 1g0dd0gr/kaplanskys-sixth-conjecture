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

public import LeanK6.Moduli.MarkedSpheres.Joint
public import LeanK6.Moduli.Stacks.Orbifolds.ClutchGauge

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open LeanK6.PeriodMaps.Spheres
open Topology Filter Finset
open scoped Classical
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.PeriodMaps
open LeanK6.PeriodMaps.Harmonic
open LeanK6.Divisibility.Orbifold
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.Moduli

variable {m r : ℕ}

variable {t s n a : ℕ} (J : Join t s n a)
  [NeZero r] (ht : 2 ≤ t) (hs : 2 ≤ s) (hn : 2 ≤ n)

abbrev Pair (t s r : ℕ) [NeZero r] := Labelled t r × Labelled s r

def movePair (t s r : ℕ) [NeZero r] : Twisted t r × Twisted s r →* Function.End (Pair t s r) where
  toFun b x := (b.1 • x.1,b.2 • x.2)
  map_one' := funext fun _ => Prod.ext (one_smul _ _) (one_smul _ _)
  map_mul' _ _ := funext fun _ => Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)

include ht hs in
theorem balance_pair (z : Four.Root r) :
    movePair t s r ((rotations J r).a z,1) = movePair t s r (1,(rotations J r).b z) :=
  funext fun _ => Prod.ext ((atMark_fixed ht _ _ z).trans (one_smul _ _).symm)
    ((one_smul _ _).trans (atMark_fixed hs _ _ z).symm)

def jointAction (r : ℕ) [NeZero r] :
    (rotations J r).Glued →* Function.End (Pair t s r) :=
  ((rotations J r).descend (movePair t s r) (balance_pair J ht hs)).choose

theorem action_clutch (b : Twisted t r × Twisted s r) (x : Pair t s r) :
    jointAction J ht hs r ((rotations J r).clutch b) x = (b.1 • x.1,b.2 • x.2) :=
  congrFun (((rotations J r).descend (movePair t s r) (balance_pair J ht hs)).choose_spec.1 b) x

def normalized (r : ℕ) [NeZero r] : Cover :=
  letI := MulAction.ofEndHom (jointAction J ht hs r)
  ⟨(rotations J r).Glued, Pair t s r⟩

instance normalizedTop : TopologicalSpace (normalized J ht hs r).space :=
  inferInstanceAs (TopologicalSpace (Pair t s r))

def normalizedClutch (r : ℕ) [NeZero r] : Twisted t r × Twisted s r →* (normalized J ht hs r).group :=
  (rotations J r).clutch

theorem normalized_smul (b : Twisted t r × Twisted s r) (x : (normalized J ht hs r).space) :
    normalizedClutch J ht hs r b • x =
      movePair t s r b x :=
  action_clutch J ht hs b x

instance normalized_continuous : ContinuousConstSMul (normalized J ht hs r).group
    (normalized J ht hs r).space where
  continuous_const_smul g := by
    obtain ⟨b,rfl⟩ := (show Function.Surjective (normalizedClutch J ht hs r)
      from (rotations J r).clutch_onto) g
    simp only [normalized_smul]
    change Continuous (fun x : Pair t s r => (b.1 • x.1,b.2 • x.2))
    exact ((continuous_const_smul b.1).comp continuous_fst).prodMk
      ((continuous_const_smul b.2).comp continuous_snd)


theorem joint_glue (g : Twisted t r × Twisted s r) (p : Pair t s r) :
    joint J r g • J.glue p.1 p.2 = J.glue (g.1 • p.1) (g.2 • p.2) :=
  (J.glue_act _ _ _ _).symm

def inclusion : Cover.Map (normalized J ht hs r) (labelled n r) where
  hom := jointIncl J r
  map x := J.glue x.1 x.2
  equiv g x := by
    obtain ⟨b,hb⟩ := (rotations J r).clutch_onto g
    change J.glue (jointAction J ht hs r g x).1 (jointAction J ht hs r g x).2 =
      jointIncl J r g • J.glue x.1 x.2
    rw [← hb,action_clutch,joint_commutes]
    exact (joint_glue J b x).symm

theorem inclusion_continuous :
    Continuous (inclusion J ht hs (r:=r)).map :=
  J.glue_continuous


end LeanK6.Divisibility.Moduli
end
