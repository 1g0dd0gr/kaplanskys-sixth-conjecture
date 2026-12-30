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

public import LeanK6.Rigidity.BoundaryForms.Coordinates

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

abbrev Form :=
  ∀ x : Stable m r, Tangent.RealMap (Ω).K.E (E.fiber (rootPoint x))

def Differentiates (b : E.Z) (w : Form hm E) : Prop :=
  ∀ (γ : C(ℝ,Labelled m r)) (v : (Ω).K.E), Line hm γ v →
    HasValue (Atlas.primitive (A:=rootAtlas m r) E b (𝟭 _) (project γ))
      (w (γ 0).proj (fromLift hm (γ 0) v))

def Equivariant (w : Form hm E) : Prop :=
  ∀ {x y : Stable m r} (g : Gauge m r) (e : rotate g y = x) v,
    w x (tangentMap hm g e v) = E.T (rootJump g e) (w y v)

theorem differentiates : Differentiates hm E ((rootCanonical hm).lift E ss a)
    (baseField hm E a) := by
  intro γ v h
  rw [field_lift hm E ss a]
  exact derivative hm E ss a h

theorem unique_form (w : Form hm E)
    (h : Differentiates hm E ((rootCanonical hm).lift E ss a) w) : w = baseField hm E a := by
  apply field_unique hm E ss a
  intro p v
  obtain ⟨γ,rfl,he⟩ := exists_line hm p v
  exact (h γ v he).unique (derivative hm E ss a he)

theorem harmonic_form :
    ∃! w : Form hm E, Equivariant hm E w ∧
      Differentiates hm E ((rootCanonical hm).lift E ss a) w :=
  ⟨baseField hm E a,⟨fun g e v => field_jump hm E ss a g e v,differentiates hm E ss a⟩,
    fun w h => unique_form hm E ss a w h.2⟩

include ss in
theorem base_push {L : LocalSystem (rootAtlas m r).Orb} (tt : L.Semisimple)
    (P : E.Flat L) (x : Stable m r) (v : (Ω).K.E) :
    baseField hm L (P.pushH a) x v = P.app (rootPoint x) (baseField hm E a x v) := by
  obtain ⟨p,rfl⟩ := labelled_surj x
  obtain ⟨v,rfl⟩ := (fromLift hm p).surjective v
  rw [field_lift hm L tt,field_lift hm E ss,atLift_push hm P ss tt]

theorem tangent_id (x : Stable m r) (v : (Ω).K.E) :
    tangentMap hm 1 (rotate_one x) v = v := by
  change deckDirection hm (root_paths hm (pick x) (pick x) (liftedJump 1 (rotate_one x))) (pick x) v = _
  have k : liftedJump 1 (rotate_one x) = 𝟙 (rootPoint (pick x).proj) :=
    (rootAtlas m r).jump_id (⟨(pick x).proj⟩ : Orbifold.Action.Chart (rooted m r))
  rw [k]
  change deckDirection hm (root_loops hm (pick x) 1) (pick x) v = _
  rw [map_one,deck_one]

theorem tangent_comp {x y z : Stable m r} (g h : Gauge m r) (e : rotate g y = x) (k : rotate h z = y)
    (v : (Ω).K.E) :
    tangentMap hm (g*h) ((rotate_mul g h z).trans ((congrArg (rotate g) k).trans e)) v =
      tangentMap hm g e (tangentMap hm h k v) := by
  subst x y
  let p := rotate g (rotate h z)
  let q := rotate h z
  have hg : rotate g (pick q).proj = (pick p).proj :=
    (congrArg (rotate g) (picked q)).trans (picked p).symm
  have hh : rotate h (pick z).proj = (pick q).proj :=
    (congrArg (rotate h) (picked z)).trans (picked q).symm
  have u : liftedJump (g*h) (rotate_mul g h z) =
      rootJump g hg ≫ rootJump h hh :=
    (rootAtlas m r).jump_comp
      (show (⟨(pick p).proj⟩ : Orbifold.Action.Chart (rooted m r)) ⟶ ⟨(pick q).proj⟩ from ⟨g,hg⟩)
      (show (⟨(pick q).proj⟩ : Orbifold.Action.Chart (rooted m r)) ⟶ ⟨(pick z).proj⟩ from ⟨h,hh⟩)
  change deckDirection hm (root_paths hm (pick p) (pick z) (liftedJump (g*h) (rotate_mul g h z)))
    (pick z) v = _
  rw [u,root_paths_comp hm (pick p) (pick q) (pick z),deck_mul,
    (root_jump_lift hm (pick q) (pick z) h hh).2]
  rfl


end LeanK6.Divisibility.RootForms
end
