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

public import LeanK6.LinkInvariants.SphericalLinks.Oriented
public import LeanK6.LinkInvariants.SphericalLinks.Evaluation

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

theorem oriented_alexander (U : Oriented A) :
    ∃ (S : Stereo) (p : List A) (u : Script p p), Realizes S u (Closure.close u.draw) ∧
      U = core (classOf (framing S u) (paint u)) ∧
      ∀ X : Class A, core X = U → ∃ G : SphereFraming (geometric S u), classOf G (paint u) = X := by
  obtain ⟨Y⟩ := U
  obtain ⟨S,p,u,v,h⟩ := alexander Y
  refine ⟨S,p,u,v,congrArg core h,fun X hx => ?_⟩
  exact (same_core_iff _ _ _).mp (hx.trans (congrArg core h))

open LeanK6.GroundField LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Ribbon
open LeanK6.PeriodMaps.Sphere.Geo

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J] [CharZero K]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (ρ : J ≃ₐ[K] SplitAlg K d) (T : LeanK6.ColoredSpheres.Braid.Crossing K J)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))

theorem evaluate_change {B : Type} [Finite B] {M : SphereLink B}
    (G H : SphereFraming M) (a : B → Fin n) :
    ∃ z : K, Framing.TwistProduct ρ T hs z ∧
      evaluate ρ T hs (Code.simple ρ) (classOf G a) =
        z * evaluate ρ T hs (Code.simple ρ) (classOf H a) :=
  Framing.change ρ T hs _ _ (change_frame G H a)

theorem geometric_trace (U : Oriented (Fin n)) :
    ∃ (S : Stereo) (p : List (Fin n)) (u : Script p p), Realizes S u (Closure.close u.draw) ∧
      U = core (classOf (framing S u) (paint u)) ∧
      ∀ X : Class (Fin n), core X = U →
        ∃ z : K, Framing.TwistProduct ρ T hs z ∧
          evaluate ρ T hs (Code.simple ρ) X =
            z * ClosedBraids.term ρ T ⟨p,artin p (loopClass u)⟩ := by
  obtain ⟨S,p,u,v,h,w⟩ := oriented_alexander U
  refine ⟨S,p,u,v,h,fun X hx => ?_⟩
  obtain ⟨G,rfl⟩ := w X hx
  obtain ⟨z,a,b⟩ := evaluate_change ρ T hs G (framing S u) (paint u)
  exact ⟨z,a,b.trans (congrArg (z * ·) (evaluate_trace ρ T hs v.positive u))⟩

end LeanK6.Divisibility.SphericalLinks
end

