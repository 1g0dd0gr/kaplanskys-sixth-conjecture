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

public import LeanK6.LinkInvariants.SphericalLinks.Core

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 4400

namespace LeanK6.Divisibility.SphericalLinks
open LeanK6.Statements LeanK6.Statements.Links
open LinkApprox Regularization Spatial Braiding SpatialBraid StereoChange
open Set Filter Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
variable {A C : Type} [Finite C] {L : SphereLink C} {F : SphereFraming L} {color : C → A}
    {S : Stereo} {p : List A} {u : Script p p} {D E : FramedLink A} {X : Class A}

open Strands

theorem change_frame (F G : SphereFraming L) (a : C → A) :
    Framing.forget (canonical (classOf F a)) = Framing.forget (canonical (classOf G a)) := by
  let : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  obtain ⟨S,p,h⟩ := L.exists_positive_chart
  obtain ⟨_,_,_,_,_,_,_,_,x,y⟩ := pair_samples F G h p
  rw [rep_canonical x p,rep_canonical y p,x.polygon.forget,y.polygon.forget]

theorem equal_frames {B : Type} [Finite B] {M : SphereLink B} {G : SphereFraming M}
    {b : B → A}
    (e : Framing.forget (canonical (classOf F color)) = Framing.forget (canonical (classOf G b))) :
    allFrames L color = allFrames M b := by
  let : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  obtain ⟨S,p,l,m⟩ := chart_pair L M
  obtain ⟨_,_,_,_,_,_,x⟩ := in_chart F l p
  obtain ⟨_,_,_,_,_,_,y⟩ := in_chart G m p
  rw [rep_canonical x p,rep_canonical y p,x.polygon.forget,y.polygon.forget] at e
  rw [← representative_frames x,← representative_frames y]
  exact (Prism.sound _ _ _ _ e).closed S

theorem frame_fiber (F : SphereFraming L) (color : C → A) (X : Class A) :
    Framing.forget (canonical X) = Framing.forget (canonical (classOf F color)) ↔
      ∃ G : SphereFraming L, classOf G color = X := by
  constructor
  · induction X using class_induction with
    | h G b =>
      intro e
      change classOf G b ∈ allFrames L color
      rw [← equal_frames e]
      exact in_allFrames G b
  rintro ⟨G,rfl⟩
  exact change_frame G F color

inductive Change {A : Type} : Class A → Class A → Prop
  | frame {C : Type} [Finite C] {L : SphereLink C} (F G : SphereFraming L) (a : C → A) :
      Change (classOf F a) (classOf G a)

theorem change_iff {Y : Class A} :
    Change X Y ↔ Framing.forget (canonical X) = Framing.forget (canonical Y) := by
  constructor
  · rintro ⟨F,G,a⟩
    exact change_frame F G a
  induction Y using class_induction with
  | h F c =>
    intro e
    obtain ⟨G,rfl⟩ := (frame_fiber F c X).mp e
    exact .frame _ _ _

def Oriented (A : Type) := Quot (@Change A)

def core (X : Class A) : Oriented A := Quot.mk _ X

def unframed (U : Oriented A) : Framing.OrientedLink A :=
  Quot.lift (fun X => Framing.forget (canonical X)) (fun _ _ e => change_iff.mp e) U

theorem unframed_core (X : Class A) : unframed (core X) = Framing.forget (canonical X) := rfl

theorem unframed_bijective (A : Type) : Function.Bijective (unframed (A:=A)) := by
  constructor
  · rintro ⟨X⟩ ⟨Y⟩ e
    exact Quot.sound (change_iff.mpr e)
  intro U
  obtain ⟨D,rfl⟩ := Framing.onto U
  obtain ⟨X,rfl⟩ := canonical_surjective A D
  exact ⟨core X,rfl⟩

def orientedEquiv (A : Type) : Oriented A ≃ Framing.OrientedLink A :=
  Equiv.ofBijective _ (unframed_bijective A)

theorem core_eq_iff {Y : Class A} :
    core X = core Y ↔ Framing.forget (canonical X) = Framing.forget (canonical Y) :=
  (unframed_bijective A).1.eq_iff.symm

theorem same_core_iff (F : SphereFraming L) (color : C → A) (X : Class A) :
    core X = core (classOf F color) ↔ ∃ G : SphereFraming L, classOf G color = X :=
  core_eq_iff.trans (frame_fiber F color X)

theorem reframe (F G : SphereFraming L) (color : C → A) :
    core (classOf F color) = core (classOf G color) := Quot.sound (.frame _ _ _)

end LeanK6.Divisibility.SphericalLinks
end

