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

public import LeanK6.LinkInvariants.SphericalLinks.Projection
public import LeanK6.LinkInvariants.SphericalLinks.Values

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LeanK6.Divisibility.SphericalLinks

open LeanK6.Statements LeanK6.Statements.Links
open LinkApprox Regularization Spatial Braiding SpatialBraid
open Set Filter Topology

open LeanK6.GroundField LeanK6.ColoredSpheres.Braid DiskBraids RibbonOperators
open LeanK6.IntegralTensors.RegularMeridian LeanK6.Ribbon
open LeanK6.PeriodMaps.Sphere.Geo
variable {K J : Type} [Field K] [Ring J] [HopfAlgebra K J] [CharZero K]
  {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)]
  (ρ : J ≃ₐ[K] SplitAlg K d) (T : Crossing K J)
  (hs : Function.Involutive (HopfAlgebra.antipode K (A := J)))

variable {A : Type} {N : A → ℕ} (P : ∀ i, J →ₐ[K] Matrix (Fin (N i)) (Fin (N i)) K)

def RibbonValue (X : Class A) (z : K) : Prop :=
  ∃ D : FramedLink A, Diagram X D ∧ D.value P T hs ρ = z

theorem ribbon_exists (X : Class A) : ∃ z, RibbonValue ρ T hs P X z := by
  obtain ⟨D,h⟩ := all_classes X
  exact ⟨_,D,h,rfl⟩

theorem ribbon_empty {X : Class A} (e : count X = 0) (z : K) :
    RibbonValue ρ T hs P X z ↔ z = 1 := by
  constructor
  · rintro ⟨D,h,rfl⟩
    rw [h.empty e,value_none]
  · rintro rfl
    obtain ⟨D,h⟩ := all_classes X
    exact ⟨D,h,by rw [h.empty e,value_none]⟩

theorem ribbon_spatial (D : FramedLink A) :
    ∃ X : Class A, RibbonValue ρ T hs P X (D.value P T hs ρ) := by
  obtain ⟨X,h⟩ := all_diagrams D
  exact ⟨X,D,h,rfl⟩

theorem ribbon_sum {X : Class A} {z : K} (h : RibbonValue ρ T hs P X z) :
    ∃ (I : Code.Carrier) (D : I.base → FramedLink (Fin n)),
      z = ∑ i, (D i).value (Code.simple ρ) T hs ρ := by
  obtain ⟨D,_,rfl⟩ := h
  exact Colors.additivity T hs ρ P D

variable {C : Type} [Finite C] {L : SphereLink C} {F : SphereFraming L} {color : C → A}

theorem HasValue.of_class {z : K} (hz : HasValue ρ T hs F color P z) :
    RibbonValue ρ T hs P (classOf F color) z := by
  obtain ⟨D,r,rfl⟩ := hz
  exact ⟨D,r.diagram,rfl⟩

theorem ribbon_planar (F : SphereFraming L) (color : C → A) :
    ∃ D : FramedLink A, Planar F color D ∧ RibbonValue ρ T hs P (classOf F color) (D.value P T hs ρ) := by
  obtain ⟨D,r⟩ := planar_exists F color
  exact ⟨D,r,D,r.diagram,rfl⟩

theorem ribbon_motion {M : SphereLink C} {G : SphereFraming M} (H : RibbonMotion F G)
    (color : C → A) :
    RibbonValue ρ T hs P (classOf F color) = RibbonValue ρ T hs P (classOf G color) :=
  congrArg (RibbonValue ρ T hs P) (motion_class H color)

end LeanK6.Divisibility.SphericalLinks
end

