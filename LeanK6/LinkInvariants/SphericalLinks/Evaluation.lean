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

public import LeanK6.LinkInvariants.SphericalLinks.Canonical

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

open LeanK6.GroundField LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Ribbon
open LeanK6.PeriodMaps.Sphere.Geo

variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J] [CharZero K]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (ρ : J ≃ₐ[K] SplitAlg K d) (T : LeanK6.ColoredSpheres.Braid.Crossing K J)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))
  {N : A → ℕ} (P : ∀ i, J →ₐ[K] Matrix (Fin (N i)) (Fin (N i)) K)

def evaluate (X : Class A) := (canonical X).value P T hs ρ

theorem evaluate_diagram (h : Diagram X D) : evaluate ρ T hs P X = D.value P T hs ρ := by
  rw [evaluate,← h.eq]

theorem ribbon_iff (X : Class A) (z : K) :
    RibbonValue ρ T hs P X z ↔ z = evaluate ρ T hs P X := by
  constructor
  · rintro ⟨D,h,rfl⟩
    exact (evaluate_diagram ρ T hs P h).symm
  · rintro rfl
    exact ⟨_,canonical_diagram X,rfl⟩

theorem value_iff (F : SphereFraming L) (color : C → A) (z : K) :
    HasValue ρ T hs F color P z ↔ z = evaluate ρ T hs P (classOf F color) := by
  constructor
  · intro h
    exact (ribbon_iff ρ T hs P _ _).mp (HasValue.of_class ρ T hs P h)
  · rintro rfl
    exact ⟨_,displays_iff.mpr rfl,rfl⟩

theorem value_unique (F : SphereFraming L) (color : C → A) :
    ∃! z, HasValue ρ T hs F color P z :=
  ⟨_,(value_iff ρ T hs P _ _ _).mpr rfl,fun _ h => (value_iff ρ T hs P _ _ _).mp h⟩

theorem ribbon_unique (X : Class A) : ∃! z, RibbonValue ρ T hs P X z :=
  ⟨_,(ribbon_iff ρ T hs P _ _).mpr rfl,fun _ h => (ribbon_iff ρ T hs P _ _).mp h⟩

theorem evaluate_motion {M : SphereLink C} {G : SphereFraming M}
    (m : RibbonMotion F G) (c : C → A) :
    evaluate ρ T hs P (classOf F c) = evaluate ρ T hs P (classOf G c) :=
  congrArg (evaluate ρ T hs P) (motion_class m c)

theorem evaluate_empty (e : count X = 0) : evaluate ρ T hs P X = 1 :=
  (ribbon_empty ρ T hs P e _).mp ((ribbon_iff ρ T hs P _ _).mpr rfl)

theorem evaluate_sum (X : Class A) :
    ∃ (I : Code.Carrier) (D : I.base → FramedLink (Fin n)),
      evaluate ρ T hs P X = ∑ i, (D i).value (Code.simple ρ) T hs ρ := by
  obtain ⟨z,h⟩ := ribbon_exists ρ T hs P X
  rw [← (ribbon_iff ρ T hs P X z).mp h]
  exact ribbon_sum ρ T hs P h

theorem evaluate_closure (h : S.Positive) (u : Script p p) :
    evaluate ρ T hs P (classOf (framing S u) (paint u)) = (Closure.close u.draw).value P T hs ρ :=
  evaluate_diagram ρ T hs P (.annular (realizes_closed S h u))

theorem evaluate_trace {p : List (Fin n)} (h : S.Positive) (u : Script p p) :
    evaluate ρ T hs (Code.simple ρ) (classOf (framing S u) (paint u)) =
       ClosedBraids.term ρ T ⟨p,artin p (loopClass u)⟩ :=
  (evaluate_closure ρ T hs (Code.simple ρ) h u).trans
    (trace_of_braid ρ T hs (realizes_closed S h u))

end LeanK6.Divisibility.SphericalLinks
end

