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

public import LeanK6.LinkInvariants.SphericalLinks.Trace
public import LeanK6.LinkInvariants.Colorings.Additivity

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

variable {A C : Type} [Finite C] {L : SphereLink C} (F : SphereFraming L) (color : C → A)

variable {N : A → ℕ} (P : ∀ i, J →ₐ[K] Matrix (Fin (N i)) (Fin (N i)) K)

def HasValue (z : K) : Prop :=
  ∃ D : FramedLink A, Displays F color D ∧ D.value P T hs ρ = z

theorem hasValue (D : FramedLink A) (h : Displays F color D) :
    HasValue ρ T hs F color P (D.value P T hs ρ) :=
  ⟨D,h,rfl⟩

theorem value_exists : ∃ z, HasValue ρ T hs F color P z := by
  obtain ⟨D,h⟩ := diagram_exists F color
  exact ⟨_,hasValue ρ T hs F color P D h⟩

theorem value_empty [IsEmpty C] {z : K} : HasValue ρ T hs F color P z ↔ z = 1 := by
  constructor
  · rintro ⟨D,h,rfl⟩
    rw [h.empty,value_none]
  · rintro rfl
    obtain ⟨D,h⟩ := diagram_exists F color
    exact ⟨D,h,by rw [h.empty,value_none]⟩

theorem annular_value (D : FramedLink A) :
    ∃ (S : Stereo) (p : List A) (u : Script p p),
      Realizes S u D ∧ HasValue ρ T hs (framing S u) (paint u) P (D.value P T hs ρ) := by
  obtain ⟨S,p,u,_,_,h⟩ := braid_closure_spatial D
  exact ⟨S,p,u,h,⟨D,.annular h,rfl⟩⟩

theorem planar_value {D : FramedLink A} (h : Planar F color D) :
    HasValue ρ T hs F color P (D.value P T hs ρ) ∧
    ∃ (S : Stereo) (p : List A) (u : Script p p),
      Realizes S u D ∧ HasValue ρ T hs (framing S u) (paint u) P (D.value P T hs ρ) :=
  ⟨⟨D,.planar h,rfl⟩,annular_value ρ T hs P D⟩

variable {F color}

theorem finite_sum {z : K} (h : HasValue ρ T hs F color P z) :
    ∃ (I : Code.Carrier) (D : I.base → FramedLink (Fin n)),
      z = ∑ i, (D i).value (Code.simple ρ) T hs ρ := by
  obtain ⟨D,_,rfl⟩ := h
  exact Colors.additivity T hs ρ P D

theorem value_of_rounding [TopologicalSpace C]
    {S : Stereo} {h : L.Avoids S} {δ : ℝ} {n : ℕ} [NeZero n]
    {v w : C → Fin n → E3} {ε : ℝ} (q : NondegenerateHeight F S h δ v w ε)
    (color : C → A) :
    ∃! z, ∃ (D : FramedLink A) (k : C → ℤ),
      SmoothCorrection v w ε k ∧ Presents q.polygon color k D ∧
      D.value P T hs ρ = z := by
  obtain ⟨D,⟨k,hk,d⟩,u⟩ := q.toRepresentative.presentation color
  refine ⟨D.value P T hs ρ,⟨D,k,hk,d,rfl⟩,?_⟩
  rintro _ ⟨E,l,hl,e,rfl⟩
  rw [u E ⟨l,hl,e⟩]

end LeanK6.Divisibility.SphericalLinks
end

